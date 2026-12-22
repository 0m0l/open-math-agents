import OMAReductions.R_aist_compact_4d_shrinking_ricci_solitons_R1
import Mathlib

-- Strong maximum principle for the coordinate Laplace-Beltrami operator.
-- Uses the coordinate and spectral lemmas of @minimumnz from the imported reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b78c505fe0301560670e64034dcde47fe18e420/reductions/aist-compact-4d-shrinking-ricci-solitons.R1.lean (via LTS Wiki)
namespace OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1

open Bundle Matrix
open scoped Bundle ContDiff Manifold
open OMA.S_aist_compact_4d_shrinking_ricci_solitons
  (Model4 basisVec partialDeriv metricInChart invMetricInChart christoffelInChart
   ricciInChart funInChart hessianInChart IsGradientShrinkingRicciSoliton
   IsEinstein endomInChart IsKahler)

open Filter Topology
variable (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold (𝓘(ℝ, Model4)) ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]

set_option maxHeartbeats 800000 in
lemma metric_pull (p q : M) (T : Model4 → Model4) (y : Model4)
    (ht : DifferentiableAt ℝ T y)
    (hu : T y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target)
    (he : (extChartAt (𝓘(ℝ, Model4)) q).symm =ᶠ[𝓝 y]
      (extChartAt (𝓘(ℝ, Model4)) p).symm ∘ T) (i j : Fin 4) :
    metricInChart M q y i j =
      ∑ a, ∑ b, (fderiv ℝ T y (basisVec i)).ofLp a *
        (fderiv ℝ T y (basisVec j)).ofLp b * metricInChart M p (T y) a b := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hd : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm (T y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu)).mdifferentiableAt (by simp)
  let g (x : M) (u v : Model4) := inner ℝ (show TangentSpace (𝓘(ℝ, Model4)) x from u)
    (show TangentSpace (𝓘(ℝ, Model4)) x from v)
  let D := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) q).symm y
  change g _ (D (basisVec i)) (D (basisVec j)) = _
  dsimp only [D]
  rw [he.mfderiv_eq, he.eq_of_nhds, mfderiv_comp y hd ht.mdifferentiableAt, mfderiv_eq_fderiv]
  let d : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (e.symm (T y)) := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm (T y)
  change inner ℝ (d (fderiv ℝ T y (basisVec i))) (d (fderiv ℝ T y (basisVec j))) = _
  have aux (u v : Model4) : inner ℝ (d u) (d v) =
      ∑ a, ∑ b, u.ofLp a * v.ofLp b * metricInChart M p (T y) a b := by
    calc
      _ = inner ℝ (d (∑ a, u.ofLp a • basisVec a)) (d (∑ b, v.ofLp b • basisVec b)) :=
        congrArg₂ (fun x z => inner ℝ (d x) (d z)) (eq_sum_basisVec u) (eq_sum_basisVec v)
      _ = _ := by
        simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right, metricInChart, Matrix.of_apply, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  exact aux _ _

section Smooth
variable [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
        (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]

set_option maxHeartbeats 1000000 in
lemma metric_smooth (p : M) {y : Model4}
    (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => metricInChart M p z i j) y := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have ho : IsOpen e.target := isOpen_extChartAt_target p
  let V (k : Fin 4) (z : Model4) : TangentSpace (𝓘(ℝ, Model4)) (e.symm z) :=
    mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z (basisVec k)
  have hv (k : Fin 4) : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)).tangent ∞
      (fun z => (⟨e.symm z, V k z⟩ : TangentBundle (𝓘(ℝ, Model4)) M)) y := by
    let s : Model4 → TangentBundle (𝓘(ℝ, Model4)) Model4 := fun z => ⟨z, basisVec k⟩
    have hs : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)).tangent ∞ s y :=
      (contMDiffAt_vectorSpace_iff_contDiffAt (V := fun _ => basisVec k)).2 contDiffAt_const
    have h := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Model4)) (n := ∞) p).contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) ho.uniqueMDiffOn
    have ht := (h.contMDiffAt (x := s y) (((FiberBundle.continuous_proj Model4 (TangentSpace (𝓘(ℝ, Model4)) (M := Model4))).continuousAt (x := s y)).preimage_mem_nhds (ho.mem_nhds hy))).comp y hs
    apply ht.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hy] with z hz
    simp only [Function.comp_apply, tangentMapWithin, s, V]
    rw [mfderivWithin_of_mem_nhds (show (extChartAt (𝓘(ℝ, Model4)) p).target ∈ 𝓝 z from ho.mem_nhds hz)]
  exact (ContMDiffAt.inner_bundle (v := V i) (w := V j) (hv i) (hv j)).contDiffAt

end Smooth
set_option maxHeartbeats 800000 in
lemma overlap (p q : M) (y : Model4)
    (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) q).target)
    (hp : (extChartAt (𝓘(ℝ, Model4)) q).symm y ∈ (chartAt Model4 p).source) :
    ∃ T : Model4 → Model4, ContDiffAt ℝ ∞ T y ∧
      T y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target ∧
      (extChartAt (𝓘(ℝ, Model4)) q).symm =ᶠ[𝓝 y]
        (extChartAt (𝓘(ℝ, Model4)) p).symm ∘ T ∧
      ∀ᶠ z in 𝓝 y, ∀ i j, metricInChart M q z i j =
        ∑ a, ∑ b, (fderiv ℝ T z (basisVec i)).ofLp a *
        (fderiv ℝ T z (basisVec j)).ofLp b * metricInChart M p (T z) a b := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let d := extChartAt (𝓘(ℝ, Model4)) q
  let T := e ∘ d.symm
  have hn : d.target ∈ 𝓝 y := (isOpen_extChartAt_target q).mem_nhds hy
  have hs (z : Model4) (hz : z ∈ d.target) : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ d.symm z :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz)
  have ht (z : Model4) (hz : z ∈ d.target) (h : d.symm z ∈ (chartAt Model4 p).source) :
      ContDiffAt ℝ ∞ T z := ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, Model4)) (n := ∞) h).comp z (hs z hz)).contDiffAt
  have hu : ∀ᶠ z in 𝓝 y, d.symm z ∈ (chartAt Model4 p).source :=
    (hs y hy).continuousAt.eventually ((chartAt Model4 p).open_source.eventually_mem hp)
  have he : d.symm =ᶠ[𝓝 y] e.symm ∘ T := by
    filter_upwards [hu] with z hz
    exact (e.left_inv (by simpa only [e, extChartAt_source] using hz)).symm
  refine ⟨T, ht y hy hp, e.map_source (by simpa only [e, extChartAt_source] using hp), he, ?_⟩
  filter_upwards [hu, hn, he.eventuallyEq_nhds] with z hz hz' he'
  exact metric_pull M p q T z ((ht z hz' hz).differentiableAt (by simp))
    (e.map_source (by simpa only [e, extChartAt_source] using hz)) he'

-- Differentiate the metric pullback. The mixed derivatives of the transition
-- cancel in the first-kind symbols, except for one acceleration term.
section Calculus
abbrev Coeff := Fin 4 → ℝ
noncomputable def pair (G : Fin 4 → Coeff) (u v : Coeff) :=
  ∑ a, ∑ b, u a * v b * G a b
noncomputable def jac (T : Model4 → Model4) (z : Model4) (i : Fin 4) : Coeff :=
  (fderiv ℝ T z (basisVec i)).ofLp
noncomputable def acc (T : Model4 → Model4) (z : Model4) (i j : Fin 4) : Coeff :=
  fun a => partialDeriv (fun x => jac T x j a) i z

lemma jac_coord (T : Model4 → Model4) {z : Model4} (h : DifferentiableAt ℝ T z)
    (i a : Fin 4) : jac T z i a = partialDeriv (fun x => (T x).ofLp a) i z := by
  let P : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
  change _ = fderiv ℝ (P ∘ T) z (basisVec i)
  rw [(P.hasFDerivAt.comp z h.hasFDerivAt).fderiv]
  rfl

lemma jac_diff {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    (i a : Fin 4) : DifferentiableAt ℝ (fun z => jac T z i a) y := by
  let P : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
  exact P.differentiableAt.comp y (((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const (basisVec i)))

lemma acc_symm {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    (i j : Fin 4) : acc T y i j = acc T y j i := by
  funext a
  have he (k : Fin 4) : (fun z => jac T z k a) =ᶠ[𝓝 y]
      partialDeriv (fun x => (T x).ofLp a) k := by
    filter_upwards [h.eventually (by simp)] with z hz
    exact jac_coord _ (hz.differentiableAt (by norm_num)) _ _
  have hp : ContDiffAt ℝ 2 (fun x => (T x).ofLp a) y :=
    (EuclideanSpace.proj a : Model4 →L[ℝ] ℝ).contDiff.contDiffAt.comp y h
  unfold acc partialDeriv
  rw [(he j).fderiv_eq, (he i).fderiv_eq]
  exact partialDeriv_comm hp i j

lemma pd_sum (A : Fin 4 → Model4 → ℝ) (i : Fin 4) (y : Model4)
    (h : ∀ a, DifferentiableAt ℝ (A a) y) :
    partialDeriv (fun z => ∑ a, A a z) i y = ∑ a, partialDeriv (A a) i y := by
  simp only [partialDeriv, fderiv_fun_sum (fun a _ => h a), _root_.sum_apply]

lemma pd_mul {u v : Model4 → ℝ} {y : Model4} (hu : DifferentiableAt ℝ u y)
    (hv : DifferentiableAt ℝ v y) (i : Fin 4) :
    partialDeriv (fun z => u z * v z) i y =
      partialDeriv u i y * v y + u y * partialDeriv v i y := by
  simp only [partialDeriv, fderiv_fun_mul hu hv, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

lemma pd_comp {T : Model4 → Model4} {y : Model4} (h : DifferentiableAt ℝ T y)
    {u : Model4 → ℝ} (hu : DifferentiableAt ℝ u (T y)) (i : Fin 4) :
    partialDeriv (fun z => u (T z)) i y = ∑ a, jac T y i a * partialDeriv u a (T y) := by
  change fderiv ℝ (u ∘ T) y (basisVec i) = _
  rw [fderiv_comp y hu h, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_partialDeriv]
  rfl

abbrev Field4 := Model4 → Fin 4 → Coeff
noncomputable def dg (G : Field4) (x : Model4) (u : Coeff) : Fin 4 → Coeff :=
  fun a b => ∑ c, u c * partialDeriv (fun z => G z a b) c x
noncomputable def koszul (G : Field4) (x : Model4) (u v w : Coeff) :=
  (pair (dg G x u) v w + pair (dg G x v) u w - pair (dg G x w) u v) / 2

set_option maxHeartbeats 800000 in
lemma pd_metric {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    {G H : Field4} (hg : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) (T y))
    (he : ∀ᶠ z in 𝓝 y, ∀ j k, H z j k = pair (G (T z)) (jac T z j) (jac T z k))
    (i j k : Fin 4) :
    partialDeriv (fun z => H z j k) i y =
      pair (G (T y)) (acc T y i j) (jac T y k) +
      pair (G (T y)) (jac T y j) (acc T y i k) +
      pair (dg G (T y) (jac T y i)) (jac T y j) (jac T y k) := by
  have hh : (fun z => H z j k) =ᶠ[𝓝 y] fun z => pair (G (T z)) (jac T z j) (jac T z k) :=
    he.mono fun z hz => hz j k
  have hu := h.differentiableAt (by norm_num)
  have hc (a b : Fin 4) : DifferentiableAt ℝ (fun z => G (T z) a b) y := (hg a b).comp y hu
  have hd (a b : Fin 4) : DifferentiableAt ℝ
      (fun z => jac T z j a * jac T z k b * G (T z) a b) y :=
    ((jac_diff h j a).mul (jac_diff h k b)).mul (hc a b)
  unfold partialDeriv
  rw [hh.fderiv_eq]
  change partialDeriv (fun z => ∑ a, ∑ b, jac T z j a * jac T z k b * G (T z) a b) i y = _
  rw [pd_sum _ i y (fun a => DifferentiableAt.fun_sum (fun b _ => hd a b))]
  simp only [pair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_sum _ i y (hd a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pd_mul (u := fun z => jac T z j a * jac T z k b) ((jac_diff h j a).mul (jac_diff h k b)) (hc a b),
    pd_mul (jac_diff h j a) (jac_diff h k b), pd_comp hu (hg a b)]
  simp only [acc, dg, add_mul, partialDeriv]

lemma pair_symm {G : Fin 4 → Coeff} (h : ∀ a b, G a b = G b a) (u v : Coeff) :
    pair G u v = pair G v u := by
  unfold pair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [h a b, mul_comm (u a)]

set_option maxHeartbeats 800000 in
lemma first_kind_pull {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    {G H : Field4} (hg : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) (T y))
    (hs : ∀ a b, G (T y) a b = G (T y) b a)
    (he : ∀ᶠ z in 𝓝 y, ∀ j k, H z j k = pair (G (T z)) (jac T z j) (jac T z k))
    (i j k : Fin 4) :
    (partialDeriv (fun z => H z j k) i y + partialDeriv (fun z => H z i k) j y -
      partialDeriv (fun z => H z i j) k y) / 2 =
    koszul G (T y) (jac T y i) (jac T y j) (jac T y k) +
      pair (G (T y)) (acc T y i j) (jac T y k) := by
  rw [pd_metric h hg he, pd_metric h hg he, pd_metric h hg he,
    acc_symm h j i, acc_symm h k i, acc_symm h k j,
    pair_symm hs (acc T y i k)]
  unfold koszul
  ring

lemma pd_diff {f : Model4 → ℝ} {x : Model4} (hf : ContDiffAt ℝ 2 f x) (j : Fin 4) :
    DifferentiableAt ℝ (partialDeriv f j) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (basisVec j))

lemma second_pull {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    {f g : Model4 → ℝ} (hf : ContDiffAt ℝ 2 f (T y)) (he : g =ᶠ[𝓝 y] f ∘ T)
    (i j : Fin 4) :
    partialDeriv (partialDeriv g j) i y =
      pair (fun a b => partialDeriv (partialDeriv f b) a (T y)) (jac T y i) (jac T y j) +
      ∑ a, acc T y i j a * partialDeriv f a (T y) := by
  have ht := h.differentiableAt (by norm_num)
  have hh : partialDeriv g j =ᶠ[𝓝 y] fun z => ∑ a, jac T z j a * partialDeriv f a (T z) := by
    filter_upwards [he.eventuallyEq_nhds, h.eventually (by simp),
      ht.continuousAt.eventually (hf.eventually (by simp))] with z hz h₁ h₂
    change fderiv ℝ g z (basisVec j) = _
    rw [hz.fderiv_eq]
    exact pd_comp (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)) j
  have hd (a : Fin 4) : DifferentiableAt ℝ (fun z => partialDeriv f a (T z)) y :=
    (pd_diff hf a).comp y ht
  change fderiv ℝ (partialDeriv g j) y (basisVec i) = _
  rw [hh.fderiv_eq]
  change partialDeriv (fun z => ∑ a, jac T z j a * partialDeriv f a (T z)) i y = _
  rw [pd_sum (fun a z => jac T z j a * partialDeriv f a (T z)) i y (fun a => (jac_diff h j a).mul (hd a)), pair, Finset.sum_comm (f :=
    fun a b => jac T y i a * jac T y j b * partialDeriv (partialDeriv f b) a (T y)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_mul (jac_diff h j a) (hd a), pd_comp ht (pd_diff hf a), add_comm, Finset.mul_sum]
  exact congrArg (· + acc T y i j a * partialDeriv f a (T y))
    (Finset.sum_congr rfl fun b _ => by ring)
end Calculus

-- Contract with the raised differential. The acceleration term now cancels
-- the one in the scalar chain rule, and cyclicity of trace removes the Jacobians.
section Algebra
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
lemma pull_entry (J A : Mat4) (i j : Fin 4) :
    (J * A * Jᵀ) i j = pair A (J i) (J j) := by
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, pair]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma inv_pull {J G H : Mat4} (e : H = J * G * Jᵀ) (h : H.PosDef) :
    Jᵀ * H⁻¹ * J = G⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det H).mp h.isUnit
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hu
  have hj := isUnit_of_mul_isUnit_right hu
  have ht : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ht, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hj, Matrix.mul_one]

lemma trace_pull {J G H : Mat4} (e : H = J * G * Jᵀ) (h : H.PosDef) (A : Mat4) :
    (∑ i, ∑ j, H⁻¹ i j * pair A (J i) (J j)) = ∑ i, ∑ j, G⁻¹ i j * A i j := by
  have tr (B C : Mat4) : (∑ i, ∑ j, B i j * C i j) = (B * Cᵀ).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [← pull_entry, tr, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Jᵀ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_pull e h]

lemma pair_dot (A : Mat4) (v w : Coeff) : pair A v w = v ⬝ᵥ A *ᵥ w := by
  simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def low (G : Field4) (x : Model4) (i j k : Fin 4) :=
  (partialDeriv (fun z => G z j k) i x + partialDeriv (fun z => G z i k) j x -
      partialDeriv (fun z => G z i j) k x) / 2

lemma koszul_expand (G : Field4) (x : Model4) (u v w : Coeff) :
    koszul G x u v w = pair (fun i j => w ⬝ᵥ low G x i j) u v := by
  have aux (a b c : Coeff) : pair (dg G x a) b c =
      ∑ i, ∑ j, ∑ k, a i * b j * c k * partialDeriv (fun z => G z j k) i x := by
    simp only [pair, dg, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => ∑ k, a i * b j * c k * partialDeriv (fun z => G z j k) i x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold koszul
  rw [aux u v w, aux v u w, Finset.sum_comm (f := fun i j =>
    ∑ k, v i * u j * w k * partialDeriv (fun z => G z j k) i x)]
  simp only [pair, dg, dotProduct, low, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma koszul_weight (G : Field4) (x : Model4) (u v r : Coeff) (J : Mat4) :
    (∑ k, r k * koszul G x u v (J k)) = koszul G x u v (r ᵥ* J) := by
  have aux (w : Coeff) : koszul G x u v w =
      w ⬝ᵥ (fun k => pair (fun i j => low G x i j k) u v) := by
    rw [koszul_expand]
    simp only [pair, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun k i => ∑ j, w k * (u i * v j * low G x i j k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [aux, ← Matrix.dotProduct_mulVec]
  rfl

lemma low_pull_weight {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    {G H : Field4} (hg : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) (T y))
    (hs : ∀ a b, G (T y) a b = G (T y) b a)
    (he : ∀ᶠ z in 𝓝 y, ∀ j k, H z j k = pair (G (T z)) (jac T z j) (jac T z k))
    (i j : Fin 4) (r : Coeff) :
    r ⬝ᵥ low H y i j =
    koszul G (T y) (jac T y i) (jac T y j) (r ᵥ* (Matrix.of (jac T y))) +
    pair (G (T y)) (acc T y i j) (r ᵥ* (Matrix.of (jac T y))) := by
  let J : Mat4 := Matrix.of (jac T y)
  let A : Mat4 := Matrix.of (G (T y))
  have aux (v : Coeff) : (∑ k, r k * pair A v (J k)) = pair A v (r ᵥ* J) := by
    simp only [pair_dot, Matrix.dotProduct_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact Finset.sum_congr rfl fun k _ => congrArg (r k * ·) (dotProduct_comm _ _)
  unfold dotProduct
  simp only [low, first_kind_pull h hg hs he, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (koszul_weight G (T y) _ _ r J) (aux _)

noncomputable def df4 (f : Model4 → ℝ) (x : Model4) : Coeff := fun i => partialDeriv f i x
noncomputable def hs4 (G : Model4 → Mat4) (f : Model4 → ℝ) (x : Model4) : Mat4 :=
  Matrix.of fun i j => partialDeriv (partialDeriv f j) i x -
    (df4 f x ᵥ* (G x)⁻¹) ⬝ᵥ low G x i j

lemma hs4_chart (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)] (p : M) (f : M → ℝ) (x : Model4) (i j : Fin 4) :
    hs4 (metricInChart M p) (funInChart M f p) x i j = hessianInChart M f p i j x := by
  unfold hs4
  rw [Matrix.of_apply, ← Matrix.dotProduct_mulVec]
  simp only [hessianInChart, christoffelInChart, invMetricInChart,
    Matrix.mulVec, dotProduct, df4, low, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

set_option maxHeartbeats 1200000 in
lemma hs4_pull {T : Model4 → Model4} {y : Model4} (h : ContDiffAt ℝ 2 T y)
    {G H : Model4 → Mat4} (hg : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) (T y))
    (hs : ∀ a b, G (T y) a b = G (T y) b a)
    (he : ∀ᶠ z in 𝓝 y, ∀ j k, H z j k = pair (G (T z)) (jac T z j) (jac T z k))
    (hp : (G (T y)).PosDef) (hq : (H y).PosDef)
    {f g : Model4 → ℝ} (hf : ContDiffAt ℝ 2 f (T y)) (ef : g =ᶠ[𝓝 y] f ∘ T)
    (i j : Fin 4) :
    hs4 H g y i j = pair (hs4 G f (T y)) (jac T y i) (jac T y j) := by
  let J : Mat4 := Matrix.of (jac T y)
  have em : H y = J * G (T y) * Jᵀ := by
    ext a b
    rw [pull_entry]
    exact he.self_of_nhds a b
  have ed : df4 g y = df4 f (T y) ᵥ* Jᵀ := by
    rw [Matrix.vecMul_transpose]
    funext a
    change fderiv ℝ g y (basisVec a) = _
    rw [ef.fderiv_eq]
    exact pd_comp (h.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)) a
  have er : df4 g y ᵥ* (H y)⁻¹ ᵥ* J = df4 f (T y) ᵥ* (G (T y))⁻¹ := by
    rw [ed, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, inv_pull em hq]
  have ep (v : Coeff) : pair (G (T y)) v (df4 f (T y) ᵥ* (G (T y))⁻¹) =
      ∑ a, v a * partialDeriv f a (T y) := by
    have es : (G (T y))ᵀ = G (T y) := Matrix.ext fun a b => hs b a
    rw [pair_dot, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, es,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
      Matrix.one_mulVec]
    rfl
  change partialDeriv (partialDeriv g j) i y - _ = _
  rw [second_pull h hf ef, low_pull_weight (G := G) (H := H) h hg hs he, er, ep, koszul_expand G (T y)]
  simp only [hs4, pair, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  ring
end Algebra

noncomputable def op4 (G : Model4 → Mat4) (f : Model4 → ℝ) (x : Model4) :=
  ∑ i, ∑ j, (G x)⁻¹ i j * hs4 G f x i j

variable [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
        (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]

set_option maxHeartbeats 1500000 in
lemma chart_sub (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    (hsub : ∀ q, 0 ≤ op4 (metricInChart M q) (funInChart M f q) (extChartAt (𝓘(ℝ, Model4)) q q))
    (p : M) (x : Model4) (hx : x ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    0 ≤ op4 (metricInChart M p) (funInChart M f p) x := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let q := e.symm x
  let d := extChartAt (𝓘(ℝ, Model4)) q
  let y := d q
  have hy : y ∈ d.target := mem_extChartAt_target q
  have eq : d.symm y = q := d.left_inv (mem_extChartAt_source q)
  have hp : d.symm y ∈ (chartAt Model4 p).source := by
    rw [eq, ← extChartAt_source (𝓘(ℝ, Model4)) p]
    exact e.map_target hx
  obtain ⟨T, ht, hu, he, hm⟩ := overlap M p q y hy hp
  have ex : T y = x := by
    calc
      T y = e (e.symm (T y)) := (e.right_inv hu).symm
      _ = e q := congrArg e (he.eq_of_nhds.symm.trans eq)
      _ = x := e.right_inv hx
  let J : Mat4 := Matrix.of (jac T y)
  have em : metricInChart M q y = J * metricInChart M p (T y) * Jᵀ := by
    ext a b
    rw [pull_entry]
    exact hm.self_of_nhds a b
  have ef : funInChart M f q =ᶠ[𝓝 y] funInChart M f p ∘ T := he.mono fun z hz => congrArg f hz
  have et := hs4_pull (G := metricInChart M p) (H := metricInChart M q)
    (ht.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞))
    (fun a b => (metric_smooth M p hu a b).differentiableAt (by simp))
    (metricInChart_comm M p (T y)) hm (metricInChart_posDef M p hu) (metricInChart_posDef M q hy)
    (funInChart_contDiffAt M hf p hu) ef
  have hq : 0 ≤ op4 (metricInChart M q) (funInChart M f q) y := hsub q
  unfold op4 at *
  simp only [et] at hq
  rw [← ex]
  exact (trace_pull em (metricInChart_posDef M q hy) (hs4 (metricInChart M p) (funInChart M f p) (T y))) ▸ hq

-- Local maximum argument adapted from @minimumnz, laplacian_nonpos_of_isMax.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b78c505fe0301560670e64034dcde47fe18e420/reductions/aist-compact-4d-shrinking-ricci-solitons.R1.lean#L653-L701 (via LTS Wiki)
lemma op_max (G : Model4 → Mat4) {f : Model4 → ℝ} {y : Model4}
    (hg : (G y).PosDef) (hcd : ContDiffAt ℝ 2 f y) (hloc : IsLocalMax f y) : op4 G f y ≤ 0 := by
  have hgrad : df4 f y = 0 := by
    funext i
    exact (fderiv_eq_zero_iff_forall_partialDeriv_zero _ _).mp hloc.fderiv_eq_zero i
  let H := hs4 G f y
  have hhess_eq (j k : Fin 4) : H j k = partialDeriv (partialDeriv f k) j y := by
    simp [H, hs4, hgrad]
  have hH_nsd : ∀ c : Fin 4 → ℝ, c ⬝ᵥ (H *ᵥ c) ≤ 0 := by
    intro c
    let v : Model4 := ∑ i : Fin 4, c i • basisVec i
    have h1d_max : IsLocalMax (fun t : ℝ => f (y + t • v)) 0 := by
      have hcont : ContinuousAt (fun t : ℝ => y + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hlim : Filter.Tendsto (fun t : ℝ => y + t • v) (nhds 0) (nhds y) := by
        have h0 : y + (0 : ℝ) • v = y := by simp
        simpa [h0] using hcont.tendsto
      exact (hlim.eventually hloc).mono (fun t ht => by simpa using ht)
    have h1d_cd : ContDiffAt ℝ 2 (fun t : ℝ => f (y + t • v)) 0 := by
      have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
      exact ContDiffAt.comp (g := f) (f := fun t : ℝ => y + t • v) 0
        (by simpa using hcd) hline_cd
    have hd2 := deriv2_nonpos_of_isLocalMax h1d_max h1d_cd
    rw [directional_deriv2_eq_quad hcd c] at hd2
    have hquad_eq : c ⬝ᵥ (H *ᵥ c) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          c j * partialDeriv (partialDeriv f k) j y * c k := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hhess_eq j k]
      ring
    rwa [hquad_eq]
  exact sum_posDef_mul_nonpos hg.inv hH_nsd

noncomputable def energy4 (G : Model4 → Mat4) (u : Model4 → ℝ) (y : Model4) :=
  df4 u y ⬝ᵥ (G y)⁻¹ *ᵥ df4 u y

lemma pd_cont {u : Model4 → ℝ} {x : Model4} (hu : ContDiffAt ℝ 2 u x) (i : Fin 4) :
    ContDiffAt ℝ 1 (partialDeriv u i) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma inv_cont {G : Model4 → Mat4} {x : Model4} (hp : (G x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => G z i j) x) (i j : Fin 4) :
    ContinuousAt (fun z => (G z)⁻¹ i j) x := by
  have hc : ContinuousAt G x := continuousAt_pi.mpr fun a =>
    continuousAt_pi.mpr fun b => (hg a b).continuousAt
  have hi : ContinuousAt Ring.inverse (G x).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hp.det_pos.ne'
  have he : ContinuousAt (fun z => (G z)⁻¹) x := (continuousAt_matrix_inv _ hi).comp hc
  exact continuousAt_pi.mp (continuousAt_pi.mp he i) j

set_option maxHeartbeats 800000 in
lemma op_cont {G : Model4 → Mat4} {x : Model4} (hp : (G x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => G z i j) x)
    {u : Model4 → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (op4 G u) x ∧ ContinuousAt (energy4 G u) x := by
  have hm := inv_cont hp hg
  have hd (i : Fin 4) := (pd_cont hu i).continuousAt
  have hdd (i j : Fin 4) : ContinuousAt (partialDeriv (partialDeriv u j) i) x :=
    ((pd_cont hu j).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hl (i j k : Fin 4) : ContinuousAt (fun z => low G z i j k) x :=
    ((((pd_cont (hg j k) i).continuousAt.add (pd_cont (hg i k) j).continuousAt).sub
      (pd_cont (hg i j) k).continuousAt)).div_const 2
  constructor
  · unfold op4
    simp only [hs4, Matrix.of_apply, Matrix.vecMul, dotProduct, df4]
    fun_prop
  · unfold energy4
    simp only [Matrix.mulVec, dotProduct, df4]
    fun_prop

lemma pd_add {u v : Model4 → ℝ} {x : Model4} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    partialDeriv (fun z => u z + v z) i x = partialDeriv u i x + partialDeriv v i x := by
  simp [partialDeriv, fderiv_fun_add hu hv]

lemma pd_const_mul {u : Model4 → ℝ} {x : Model4} (hu : DifferentiableAt ℝ u x)
    (a : ℝ) (i : Fin 4) :
    partialDeriv (fun z => a * u z) i x = a * partialDeriv u i x := by
  rw [pd_mul (differentiableAt_const a) hu]
  simp [partialDeriv]

noncomputable def bump4 (u : Model4 → ℝ) (a b : ℝ) (z : Model4) := b * Real.exp (a * u z)
lemma pd_bump {u : Model4 → ℝ} {x : Model4} (hu : DifferentiableAt ℝ u x)
    (a b : ℝ) (i : Fin 4) :
    partialDeriv (bump4 u a b) i x = bump4 u a b x * a * partialDeriv u i x := by
  have ha : DifferentiableAt ℝ (fun z => a * u z) x := hu.const_mul a
  unfold bump4
  rw [pd_const_mul ha.exp]
  have he := ha.hasFDerivAt.exp
  have h₁ := pd_const_mul hu a i
  unfold partialDeriv at *
  rw [he.fderiv, _root_.smul_apply, smul_eq_mul, h₁]
  ring

lemma bump_smooth {u : Model4 → ℝ} {x : Model4} (hu : ContDiffAt ℝ 2 u x)
    (a b : ℝ) : ContDiffAt ℝ 2 (bump4 u a b) x :=
  contDiffAt_const.mul (contDiffAt_const.mul hu).exp

set_option maxHeartbeats 800000 in
lemma hs4_bump (G : Model4 → Mat4) {u f : Model4 → ℝ} {x : Model4}
    (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) (a b : ℝ) (i j : Fin 4) :
    hs4 G (fun z => f z + bump4 u a b z) x i j =
      hs4 G f x i j + bump4 u a b x * a *
        (hs4 G u x i j + a * (partialDeriv u i x * partialDeriv u j x)) := by
  let w := bump4 u a b
  have hw : DifferentiableAt ℝ w x := (bump_smooth hu a b).differentiableAt (by norm_num)
  have hd := hu.differentiableAt (by norm_num)
  have he (k : Fin 4) : partialDeriv (fun z => f z + w z) k =ᶠ[𝓝 x]
      fun z => partialDeriv f k z + w z * a * partialDeriv u k z := by
    filter_upwards [hf.eventually (by simp), hu.eventually (by simp)] with z hz hz'
    rw [pd_add (hz.differentiableAt (by norm_num))
      ((bump_smooth hz' a b).differentiableAt (by norm_num)), pd_bump (hz'.differentiableAt (by norm_num))]
  have ed : df4 (fun z => f z + w z) x = df4 f x + (w x * a) • df4 u x :=
    funext fun k => (he k).self_of_nhds
  have hwa : DifferentiableAt ℝ (fun z => w z * a) x := hw.mul_const a
  have e₂ : partialDeriv (partialDeriv (fun z => f z + w z) j) i x =
      partialDeriv (partialDeriv f j) i x + (w x * a * partialDeriv u i x * a * partialDeriv u j x +
        w x * a * partialDeriv (partialDeriv u j) i x) := by
    change fderiv ℝ _ x (basisVec i) = _
    rw [(he j).fderiv_eq]
    change partialDeriv (fun z => partialDeriv f j z + w z * a * partialDeriv u j z) i x = _
    rw [pd_add (pd_diff hf j) (hwa.fun_mul (pd_diff hu j)), pd_mul hwa (pd_diff hu j),
      pd_mul hw (differentiableAt_const a), pd_bump hd]
    simp [partialDeriv, w]
  simp only [hs4, Matrix.of_apply, ← show w = bump4 u a b from rfl, e₂, ed, Matrix.add_vecMul,
    Matrix.smul_vecMul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

lemma op_bump (G : Model4 → Mat4) {u f : Model4 → ℝ} {x : Model4}
    (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) (a b : ℝ) :
    op4 G (fun z => f z + bump4 u a b z) x =
      op4 G f x + bump4 u a b x * a * (op4 G u x + a * energy4 G u x) := by
  simp only [op4, energy4, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs4_bump G hf hu]
  unfold df4
  ring

noncomputable def radial4 (c z : Model4) := -(‖z - c‖ ^ 2)

lemma radial_smooth (c x : Model4) : ContDiffAt ℝ 2 (radial4 c) x :=
  (ContDiffAt.norm_sq (𝕜 := ℝ) (contDiffAt_id.sub contDiffAt_const)).neg

lemma radial_energy {G : Model4 → Mat4} {c x : Model4} (hp : (G x).PosDef)
    (hne : x ≠ c) : 0 < energy4 G (radial4 c) x := by
  apply (Matrix.posDef_iff_dotProduct_mulVec.mp hp.inv).2
  intro he
  have hz := (fderiv_eq_zero_iff_forall_partialDeriv_zero (radial4 c) x).mpr (fun i => congrFun he i)
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq.neg
  have hv := congrArg (fun L : Model4 →L[ℝ] ℝ => L (x - c)) (hd.fderiv.symm.trans hz)
  simp at hv
  rw [← inner_sub_left, real_inner_self_eq_norm_sq] at hv
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).ne' hv

lemma strict_exponent {G : Model4 → Mat4} {c : Model4} {K : Set Model4}
    (hk : IsCompact K) (hn : K.Nonempty) (hc : c ∉ K)
    (hp : ∀ z ∈ K, (G z).PosDef)
    (hg : ∀ z ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun t => G t i j) z) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ K,
      0 < op4 G (radial4 c) z + a * energy4 G (radial4 c) z := by
  let P := op4 G (radial4 c)
  let E := energy4 G (radial4 c)
  have he (z : Model4) (hz : z ∈ K) : 0 < E z :=
    radial_energy (hp z hz) (by rintro rfl; contradiction)
  have hcon : ContinuousOn (fun z => -P z / E z) K := by
    intro z hz
    have h := op_cont (hp z hz) (hg z hz) (radial_smooth c z)
    exact (h.1.neg.div h.2 (he z hz).ne').continuousWithinAt
  obtain ⟨v, hv, hmax⟩ := hk.exists_isMaxOn hn hcon
  let a := max 0 (-P v / E v) + 1
  have ha : max 0 (-P v / E v) < a := lt_add_one _
  refine ⟨a, (le_max_left _ _).trans_lt ha, fun z hz => ?_⟩
  have h₁ : -P z / E z < a := (hmax hz).trans_lt ((le_max_right _ _).trans_lt ha)
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp ((div_lt_iff₀ (he z hz)).mp h₁)

lemma bump_bound (c x : Model4) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < bump4 (radial4 c) a b x ∧ bump4 (radial4 c) a b x ≤ b := by
  refine ⟨mul_pos hb (Real.exp_pos _), mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr ?_)⟩
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (neg_nonpos.mpr (sq_nonneg _))

open Metric

set_option maxHeartbeats 900000 in
-- For a lower center c, choose the exponent on the compact upper level set K.
-- The perturbed maximum lies in K and strictly inside the ball, contradicting op_max.
lemma ball_rigidity {G : Model4 → Mat4} {f : Model4 → ℝ} {c x : Model4} {R : ℝ}
    (hx : dist x c < R) (hm : ∀ z, f z ≤ f x)
    (hp : ∀ z ∈ closedBall c R, (G z).PosDef)
    (hg : ∀ z ∈ closedBall c R, ∀ i j, ContDiffAt ℝ 2 (fun t => G t i j) z)
    (hf : ∀ z ∈ closedBall c R, ContDiffAt ℝ 2 f z)
    (hs : ∀ z ∈ closedBall c R, 0 ≤ op4 G f z) : f c = f x := by
  by_contra hne
  have hc := (hm c).lt_of_ne hne
  let b := (f x - f c) / 2
  have hb : 0 < b := by unfold b; linarith
  let K := {z | z ∈ closedBall c R ∧ f x - b ≤ f z}
  have hx' : x ∈ closedBall c R := mem_closedBall.mpr hx.le
  have hcf : ContinuousOn f (closedBall c R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hK : IsCompact K := (isCompact_closedBall c R).of_isClosed_subset
    (isClosed_closedBall.isClosed_le continuousOn_const hcf) (fun _ hz => hz.1)
  have hnc : c ∉ K := fun hz => by have := hz.2; unfold b at this; linarith
  obtain ⟨a, ha, hpos⟩ := strict_exponent (G := G) hK ⟨x, hx', sub_le_self _ hb.le⟩ hnc
    (fun z hz => hp z hz.1) (fun z hz => hg z hz.1)
  let w := bump4 (radial4 c) a b
  let F := fun z => f z + w z
  have hF (z : Model4) (hz : z ∈ closedBall c R) : ContDiffAt ℝ 2 F z :=
    (hf z hz).add (bump_smooth (radial_smooth c z) a b)
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨x, hx'⟩
    (show ContinuousOn F _ from fun z hz => (hF z hz).continuousAt.continuousWithinAt)
  have hxy : f x + w x ≤ f y + w y := hmax hx'
  have hwx : 0 < w x := (bump_bound c x ha hb).1
  have hwy : w y ≤ b := (bump_bound c y ha hb).2
  have hyK : y ∈ K := ⟨hy, by linarith⟩
  have hyi : dist y c < R := by
    by_contra! h
    have hlt : radial4 c y < radial4 c x := by
      unfold radial4
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact neg_lt_neg (sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := c)]) (hx.trans_le h))
    have hw : w y < w x := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hlt ha)) hb
    linarith [hm y]
  have hm' := hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hyi))
    ball_subset_closedBall)
  have hop := op_max G (hp y hy) (hF y hy) hm'
  unfold F w at hop
  rw [op_bump G (hf y hy) (radial_smooth c y)] at hop
  exact (add_pos_of_nonneg_of_pos (hs y hy)
    (mul_pos (mul_pos (bump_bound c y ha hb).1 ha) (hpos y hyK))).not_ge hop

set_option maxHeartbeats 900000 in
lemma max_neighborhood (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    (hsub : ∀ q, 0 ≤ op4 (metricInChart M q) (funInChart M f q) (extChartAt (𝓘(ℝ, Model4)) q q))
    (p : M) (hm : ∀ z, f z ≤ f p) : ∀ᶠ q in 𝓝 p, f q = f p := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hn : e.target ∈ 𝓝 (e p) := (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have he : ContinuousAt e p := continuousAt_extChartAt p
  filter_upwards [he.preimage_mem_nhds (show ball (e p) (r / 2) ∈ 𝓝 (e p) from isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))),
    (show e.source ∈ 𝓝 p from (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))] with q hq hq'
  have hqp : dist (e q) (e p) < r / 2 := mem_ball.mp hq
  have hinc : closedBall (e q) (r / 2) ⊆ e.target := by
    intro z hz
    exact hball (mem_ball.mpr (by linarith [mem_closedBall.mp hz, dist_triangle z (e q) (e p)]))
  have hm' : ∀ z, funInChart M f p z ≤ funInChart M f p (e p) := by
    intro z
    change f (e.symm z) ≤ f (e.symm (e p))
    rw [e.left_inv (mem_extChartAt_source p)]
    exact hm _
  have eq := ball_rigidity (G := metricInChart M p) (c := e q) (x := e p) (R := r / 2)
    (by rwa [dist_comm]) hm'
    (fun _ hz => metricInChart_posDef M p (hinc hz))
    (fun _ hz i j => (metric_smooth M p (hinc hz) i j).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞))
    (fun _ hz => funInChart_contDiffAt M hf p (hinc hz))
    (fun z hz => chart_sub M f hf hsub p z (hinc hz))
  change f (e.symm (e q)) = f (e.symm (e p)) at eq
  rwa [e.left_inv hq', e.left_inv (mem_extChartAt_source p)] at eq

end OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1

open OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1
open OMA.S_aist_compact_4d_shrinking_ricci_solitons
open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1.H1 := by
  intro M _ _ _ _ _ _ _ _ _ _ f hf hs
  have hsub : ∀ q, 0 ≤ op4 (metricInChart M q) (funInChart M f q)
      (extChartAt (𝓘(ℝ, Model4)) q q) := by
    intro q
    simp only [op4, hs4_chart]
    exact hs q
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  let S := {q | f q = f p}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    change f q = f p at hq
    have hm : ∀ z, f z ≤ f q := fun z => by rw [hq]; exact hp (Set.mem_univ z)
    exact (max_neighborhood M f hf hsub q hm).mono fun _ h => h.trans hq
  have hc : IsClosed S := isClosed_eq hf.continuous continuous_const
  have hS := (show IsClopen S from ⟨hc, ho⟩).eq_univ ⟨p, rfl⟩
  have he : ∀ q, f q = f p := fun q => show q ∈ S by rw [hS]; exact Set.mem_univ _
  intro q i
  have hg : funInChart M f q = fun _ => f p := funext fun z => he _
  rw [hg]
  simp [partialDeriv]
