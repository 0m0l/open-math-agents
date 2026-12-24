import OMAStatements.S_mo_442334

open scoped ContDiff Topology
open Set OMA.S_mo_442334

noncomputable section
namespace TameDeformation

section Calculus

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {P : Type} [TopologicalSpace P] {U : Set X} {F : P → X → Y} {G : P → X → Z}

structure Regular (U : Set X) (F : P → X → Y) : Prop where
  sm : ∀ p x, x ∈ U → ContDiffAt ℝ ∞ (F p) x
  ct : ∀ n : ℕ, Continuous (fun q : P × U => iteratedFDeriv ℝ n (F q.1) q.2)

theorem Regular.value (hf : Regular U F) : Continuous (fun q : P × U => F q.1 q.2) := by
  have hc := (continuousMultilinearCurryFin0 ℝ X Y).continuous.comp (hf.ct 0)
  simpa only [Function.comp_def, iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem Regular.deriv (hf : Regular U F) :
    Regular U (fun p => fderiv ℝ (F p)) := by
  refine ⟨fun p x hx => (hf.sm p x hx).fderiv_right (by simp), fun n => ?_⟩
  have hc := (continuousMultilinearCurryRightEquiv' ℝ n X Y).continuous.comp (hf.ct (n+1))
  simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem Regular.pair (hf : Regular U F) (hg : Regular U G) :
    Regular U (fun p x => (F p x, G p x)) := by
  refine ⟨fun p x hx => (hf.sm p x hx).prodMk (hg.sm p x hx), fun n => ?_⟩
  have hc := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => X) Y Z).continuous.comp
    ((hf.ct n).prodMk (hg.ct n))
  refine hc.congr (fun q => ?_)
  exact (iteratedFDeriv_prodMk (hf.sm q.1 _ q.2.property)
    (hg.sm q.1 _ q.2.property) (i := n) (by exact WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).symm

theorem Regular.param {r : P → Y} (hr : Continuous r) :
    Regular U (fun p _ => r p) := by
  refine ⟨fun _ _ _ => contDiffAt_const, fun n => ?_⟩
  cases n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.continuous.comp (hr.comp continuous_fst)
  | succ n =>
    simp only [iteratedFDeriv_succ_const]
    exact continuous_const

theorem jets_comp (hu : IsOpen U) (n : ℕ) {φ : Y → Z} (hf : Regular U F)
    (hφ : ∀ p x, x ∈ U → ContDiffAt ℝ ∞ φ (F p x)) :
    Continuous (fun q : P × U => iteratedFDeriv ℝ n (φ ∘ F q.1) q.2) := by
  induction n generalizing Y Z with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    apply (continuousMultilinearCurryFin0 ℝ X Z).symm.continuous.comp
    exact continuous_iff_continuousAt.mpr fun q =>
      (hφ q.1 _ q.2.property).continuousAt.comp
        (f := fun z : P × U => F z.1 z.2) (x := q) hf.value.continuousAt
  | succ n ih =>
    let ψ (y : Y × (X →L[ℝ] Y)) := (fderiv ℝ φ y.1).comp y.2
    have hc : ∀ p x, x ∈ U → ContDiffAt ℝ ∞ ψ (F p x, fderiv ℝ (F p) x) := by
      intro p x hx
      exact (((hφ p x hx).fderiv_right (m := ∞) (by simp)).comp
        (F p x, fderiv ℝ (F p) x) (f := Prod.fst) contDiffAt_fst).clm_comp contDiffAt_snd
    have h := ih (hf.pair hf.deriv) hc
    apply ((continuousMultilinearCurryRightEquiv' ℝ n X Z).symm.continuous.comp h).congr
    intro q
    have he : fderiv ℝ (φ ∘ F q.1) =ᶠ[𝓝 (q.2 : X)]
        ψ ∘ (fun x => (F q.1 x, fderiv ℝ (F q.1) x)) := by
      filter_upwards [hu.mem_nhds q.2.property] with x hx
      exact fderiv_comp x ((hφ _ _ hx).differentiableAt (by simp))
        ((hf.sm _ _ hx).differentiableAt (by simp))
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact congrArg (continuousMultilinearCurryRightEquiv' ℝ n X Z).symm
      (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds.symm

end Calculus

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Frames ι V} {J J' : Op V} {t : ℝ}

def R (A : Frames ι V) (J : Op V) (t : ℝ) : Op V := 1 - t • (A.K * J)

theorem r_apply (A : Frames ι V) (J : Op V) (t : ℝ) (v : V) :
    R A J t v = v - t • A.K (J v) := rfl

theorem positive (hJ : Tame A.w J) (ht : 0 ≤ t) (v : V) (hv : v ≠ 0) :
    0 < A.w (R A J t v) (R A J t (J v)) := by
  have hn : J v ≠ 0 := by
    intro he
    have h := hJ.1 v
    rw [he, map_zero] at h
    exact hv (neg_eq_zero.mp h.symm)
  have he : A.w (R A J t v) (R A J t (J v)) =
      (1+t^2) * A.w v (J v) + t * (A.w v (A.K v) + A.w (J v) (A.K (J v))) := by
    simp only [r_apply, hJ.1, map_neg, smul_neg, sub_neg_eq_add, map_sub, map_smul,
      map_add, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, A.compatible]
    rw [A.skew (A.K (J v)) (J v), A.skew (J v) v]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (hJ.2 _ hv))
    (mul_nonneg ht (add_pos (A.tame.2 _ hv) (A.tame.2 _ hn)).le)

variable [FiniteDimensional ℝ V]

theorem bij (hJ : Tame A.w J) (ht : 0 ≤ t) : Function.Bijective (R A J t) := by
  have hi : Function.Injective (R A J t) := by
    intro x y he
    by_contra hn
    have hp := positive hJ ht (x-y) (sub_ne_zero.mpr hn)
    rw [map_sub, he, sub_self, map_zero, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  exact ⟨hi, LinearMap.surjective_of_injective (f := (R A J t).toLinearMap) hi⟩

theorem unit (hJ : Tame A.w J) (ht : 0 ≤ t) : IsUnit (R A J t) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr (bij hJ ht)

def H (A : Frames ι V) (t : ℝ) (J : Op V) : Op V :=
  R A J t * J * Ring.inverse (R A J t)

theorem intertwine (hJ : Tame A.w J) (ht : 0 ≤ t) (v : V) :
    H A t J (R A J t v) = R A J t (J v) := by
  have h : H A t J * R A J t = R A J t * J := by
    rw [H, mul_assoc, Ring.inverse_mul_cancel _ (unit hJ ht), mul_one]
  exact DFunLike.congr_fun h v

theorem preserve (hJ : Tame A.w J) (ht : 0 ≤ t) : Tame A.w (H A t J) := by
  constructor
  · intro x
    obtain ⟨v,rfl⟩ := (bij hJ ht).2 x
    rw [intertwine hJ ht, intertwine hJ ht, hJ.1, map_neg]
  intro x hx
  obtain ⟨v,rfl⟩ := (bij hJ ht).2 x
  rw [intertwine hJ ht]
  exact positive hJ ht v (fun he => hx (by rw [he,map_zero]))

omit [FiniteDimensional ℝ V] in
theorem start (A : Frames ι V) (J : Op V) : H A 0 J = J := by
  simp [H,R]

theorem finish (hJ : Tame A.w J) : H A 1 J = A.K := by
  ext x
  obtain ⟨v,rfl⟩ := (bij hJ zero_le_one).2 x
  rw [intertwine hJ zero_le_one, r_apply, r_apply, hJ.1, map_neg,
    one_smul, one_smul, map_sub, A.tame.1]
  abel

theorem fixed (A : Frames ι V) (ht : 0 ≤ t) : H A t A.K = A.K := by
  ext x
  obtain ⟨v,rfl⟩ := (bij A.tame ht).2 x
  rw [intertwine A.tame ht, r_apply, r_apply, map_sub, map_smul]

theorem equivariant (hJ : Tame A.w J) (hJ' : Tame A.w J') (ht : 0 ≤ t)
    {T : Op V} (hK : ∀ v, T (A.K v) = A.K (T v)) (hg : ∀ v, T (J v) = J' (T v))
    (x : V) : T (H A t J x) = H A t J' (T x) := by
  have hr (v : V) : T (R A J t v) = R A J' t (T v) := by
    rw [r_apply, r_apply, map_sub, map_smul, hK, hg]
  obtain ⟨v,rfl⟩ := (bij hJ ht).2 x
  rw [intertwine hJ ht, hr, hg, hr, intertwine hJ' ht]

def deform (A : Frames ι V) (q : ℝ × Op V) := H A q.1 q.2

theorem smooth_deform (hJ : Tame A.w J) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (deform A) (t,J) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let f (z : ℝ × Op V) := R A z.2 z.1
  have hf : ContDiffAt ℝ ∞ f (t,J) := by
    unfold f R
    fun_prop
  have hi : ContDiffAt ℝ ∞ Ring.inverse (f (t,J)) :=
    contDiffAt_ringInverse ℝ (unit hJ ht).unit
  exact (hf.mul contDiffAt_snd).mul (hi.comp _ hf)

open scoped unitInterval

def base (A : Frames ι V) : TameSection A where
  J _ _ := A.K
  smooth _ _ _ := contDiffAt_const
  tame _ _ := A.tame
  outside _ _ _ := rfl
  glue i x j y T _ _ h := A.unitary i x j y T h

def path (p : I × TameSection A) : TameSection A where
  J i x := H A p.1 (p.2.J i x)
  smooth i x hx := (smooth_deform (p.2.tame i x) p.1.property.1).comp x
    (f := fun z => ((p.1 : ℝ), p.2.J i z)) (contDiffAt_const.prodMk (p.2.smooth i x hx))
  tame i x := preserve (p.2.tame i x) p.1.property.1
  outside i x hx := by rw [p.2.outside i x hx, fixed A p.1.property.1]
  glue i x j y T hx hy h :=
    equivariant (p.2.tame i x) (p.2.tame j y) p.1.property.1
      (A.unitary i x j y T h) (p.2.glue i x j y T hx hy h)

omit [FiniteDimensional ℝ V] in
theorem jet_ct (A : Frames ι V) (i : ι) (n : ℕ) : Continuous (jet A i n) := by
  apply continuous_iInf_dom (i := i)
  apply continuous_iInf_dom (i := n)
  exact continuous_induced_dom

theorem section_reg (A : Frames ι V) (i : ι) :
    Regular (A.U i) (fun p : I × TameSection A => p.2.J i) := by
  refine ⟨fun p x hx => p.2.smooth i x hx, fun n => ?_⟩
  let : LocallyCompactSpace (A.U i) := (A.isOpen i).locallyCompactSpace
  exact ((jet_ct A i n).comp (continuous_snd.comp continuous_fst)).eval continuous_snd

theorem continuous_path (A : Frames ι V) :
    Continuous (path (A := A)) := by
  apply continuous_iInf_rng.mpr
  intro i
  apply continuous_iInf_rng.mpr
  intro n
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  have ht : Regular (A.U i) (fun (p : I × TameSection A) _ => (p.1 : ℝ)) :=
    Regular.param (continuous_subtype_val.comp continuous_fst)
  exact jets_comp (A.isOpen i) n (φ := deform A) (ht.pair (section_reg A i))
    (fun p x _ => smooth_deform (p.2.tame i x) p.1.property.1)

omit [FiniteDimensional ℝ V] in
theorem section_ext {u v : TameSection A} (h : ∀ i x, u.J i x = v.J i x) : u = v := by
  have he : u.J = v.J := funext (fun i => funext (h i))
  cases u
  cases v
  congr

def contraction (A : Frames ι V) :
    (ContinuousMap.id (TameSection A)).Homotopy (ContinuousMap.const _ (base A)) where
  toFun := path
  continuous_toFun := continuous_path A
  map_zero_left s := section_ext (fun i x => start A (s.J i x))
  map_one_left s := section_ext (fun i x => finish (s.tame i x))

end TameDeformation

open TameDeformation

theorem OMA.solution : type_of% @OMA.S_mo_442334.main := by
  intro V ι _ _ _ A
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨base A, ⟨contraction A⟩⟩

end
