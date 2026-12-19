import OMAStatements.S_mo_500383
import Mathlib

-- Problem: mo-500383
-- Upstream: https://mathoverflow.net/questions/500383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_500383
open OMA.S_mo_500383
noncomputable section
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
variable {m n : ℕ} {M : Set (E m)} {Y : Type} [TopologicalSpace Y]

def emb (x : Conf M n) : SinhaCompact M n :=
  ⟨sinhaEmbed M n x, subset_closure (Set.mem_range_self x)⟩

lemma dense : DenseRange (emb (M := M) (n := n)) := by
  exact (denseRange_inclusion_iff (subset_closure (s := Set.range (sinhaEmbed M n)))).2
    Set.Subset.rfl |>.comp Set.rangeFactorization_surjective.denseRange
      (continuous_inclusion subset_closure)

structure Action (Y : Type) [TopologicalSpace Y] (M : Set (E m)) where
  f : Y → E m → E m
  g : Y → E m → E m
  cf : Continuous (fun p : Y × E m => f p.1 p.2)
  df : ∀ y x, DifferentiableAt ℝ (f y) x
  dg : ∀ y x, DifferentiableAt ℝ (g y) x
  cd : Continuous (fun p : Y × E m => fderiv ℝ (f p.1) p.2)
  inv : ∀ y x, g y (f y x) = x
  mem : ∀ y x, x ∈ M → f y x ∈ M

namespace Action
variable (A : Action Y M)

def avg (y : Y) (a b v : E m) :=
  ∫ t : ℝ in (0)..1, fderiv ℝ (A.f y) (b + t • (a - b)) v

lemma avg_sub (y : Y) (a b : E m) :
    A.avg y a b (a - b) = A.f y a - A.f y b := by
  have h : Continuous (fun t : ℝ => fderiv ℝ (A.f y) (b + t • (a - b))) :=
    A.cd.comp (continuous_const.prodMk (by fun_prop))
  unfold avg
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => b + s • (a - b)) (a - b) t := by
    simpa using ((hasDerivAt_id' t).smul_const (a - b)).const_add b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := A.f y ∘ (fun s : ℝ => b + s • (a - b)))
    (fun t _ => (A.df y _).hasFDerivAt.comp_hasDerivAt t (d t))
    ((h.clm_apply continuous_const).intervalIntegrable _ _)]
  simp

def pos (z : SinhaCompact M n) (i : Fin n) : E m := z.val.1 i
def vec (z : SinhaCompact M n) (p : PairIdx n) : E m := z.val.2 p

lemma cp (i : Fin n) : Continuous (fun z : SinhaCompact M n => pos z i) := by
  unfold pos
  fun_prop

lemma cv (p : PairIdx n) : Continuous (fun z : SinhaCompact M n => vec z p) := by
  unfold vec
  fun_prop

lemma rel (z : SinhaCompact M n) (p : PairIdx n) :
    ‖pos z p.val.1 - pos z p.val.2‖ • vec z p = pos z p.val.1 - pos z p.val.2 := by
  have c := (cp (M := M) p.val.1).sub (cp p.val.2)
  refine congrFun (dense.equalizer (c.norm.smul (cv p)) c ?_) z
  funext x
  change ‖(x.val p.val.1 : E m) - x.val p.val.2‖ •
    (‖(x.val p.val.1 : E m) - x.val p.val.2‖⁻¹ •
      ((x.val p.val.1 : E m) - x.val p.val.2)) = _
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (fun e => p.property (x.property (Subtype.ext e)))))]
  rfl


def raw (y : Y) (z : SinhaCompact M n) (p : PairIdx n) :=
  A.avg y (pos z p.val.1) (pos z p.val.2) (vec z p)

lemma scaled (y : Y) (z : SinhaCompact M n) (p : PairIdx n) :
    ‖pos z p.val.1 - pos z p.val.2‖ • A.raw y z p =
      A.f y (pos z p.val.1) - A.f y (pos z p.val.2) := by
  rw [← A.avg_sub]
  unfold raw avg
  rw [← intervalIntegral.integral_smul]
  simp_rw [← map_smul, rel z p]

lemma nz (y : Y) (z : SinhaCompact M n) (p : PairIdx n) :
    A.raw y z p ≠ 0 := by
  intro h
  have he := A.scaled y z p
  rw [h, smul_zero] at he
  have eq := Function.LeftInverse.injective (A.inv y) (sub_eq_zero.mp he.symm)
  unfold raw avg at h
  rw [eq] at h
  simp only [sub_self, smul_zero, add_zero, intervalIntegral.integral_const,
    sub_zero, one_smul] at h
  let b := pos z p.val.2
  have d := (A.dg y (A.f y b)).hasFDerivAt.comp b (A.df y b).hasFDerivAt
  rw [show A.g y ∘ A.f y = id from funext (A.inv y)] at d
  have k := DFunLike.congr_fun (d.unique (hasFDerivAt_id (𝕜 := ℝ) b)) (vec z p)
  change fderiv ℝ (A.g y) (A.f y b) (fderiv ℝ (A.f y) (pos z p.val.2) (vec z p)) =
    vec z p at k
  rw [h, map_zero] at k
  have u : ‖vec z p‖ = 1 := by
    simp [vec]
  rw [← k, norm_zero] at u
  exact zero_ne_one u

lemma cr (p : PairIdx n) :
    Continuous (fun q : Y × SinhaCompact M n => A.raw q.1 q.2 p) := by
  unfold raw avg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  unfold Function.uncurry
  have a := (cp (M := M) p.val.1).comp
    (continuous_snd.comp (continuous_fst (X := Y × SinhaCompact M n) (Y := ℝ)))
  have b := (cp (M := M) p.val.2).comp
    (continuous_snd.comp (continuous_fst (X := Y × SinhaCompact M n) (Y := ℝ)))
  exact (A.cd.comp ((continuous_fst.comp continuous_fst).prodMk
    (b.add (continuous_snd.smul (a.sub b))))).clm_apply
      ((cv p).comp (continuous_snd.comp continuous_fst))

def liftMap (y : Y) (z : SinhaCompact M n) : (Fin n → M) × (PairIdx n → Sphere m) :=
  (fun i => ⟨A.f y (pos z i), A.mem y _ (z.val.1 i).property⟩,
   fun p => ⟨‖A.raw y z p‖⁻¹ • A.raw y z p, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (A.nz y z p))⟩)

lemma cl : Continuous (fun q : Y × SinhaCompact M n => A.liftMap q.1 q.2) := by
  refine Continuous.prodMk (continuous_pi fun i => Continuous.subtype_mk ?_ _)
    (continuous_pi fun p => Continuous.subtype_mk ?_ _)
  · exact A.cf.comp (continuous_fst.prodMk ((cp i).comp continuous_snd))
  · exact ((A.cr p).norm.inv₀ (fun q => norm_ne_zero_iff.mpr (A.nz _ _ _))).smul (A.cr p)


def actConf (y : Y) (x : Conf M n) : Conf M n :=
  ⟨fun i => ⟨A.f y (x.val i), A.mem y _ (x.val i).property⟩, by
    intro i j h
    exact x.property (Subtype.ext (Function.LeftInverse.injective (A.inv y)
      (congrArg Subtype.val h)))⟩

lemma onConf (y : Y) (x : Conf M n) :
    A.liftMap y (emb x) = sinhaEmbed M n (A.actConf y x) := by
  refine Prod.ext rfl (funext fun p => Subtype.ext ?_)
  let z := emb x
  let r := ‖pos z p.val.1 - pos z p.val.2‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun e => p.property (x.property (Subtype.ext e))))
  let v := A.raw y z p
  let w := A.f y (pos z p.val.1) - A.f y (pos z p.val.2)
  change ‖v‖⁻¹ • v = ‖w‖⁻¹ • w
  have hw : w = r • v := (A.scaled y z p).symm
  rw [hw, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, mul_smul,
    inv_smul_smul₀ hr.ne']

def act (y : Y) (z : SinhaCompact M n) : SinhaCompact M n :=
  ⟨A.liftMap y z, by
    have c : Continuous (A.liftMap y (n := n)) :=
      A.cl.comp (continuous_const.prodMk continuous_id)
    apply closure_minimal _ (isClosed_closure.preimage c) (dense z)
    rintro _ ⟨x, rfl⟩
    exact subset_closure ⟨A.actConf y x, (A.onConf y x).symm⟩⟩

lemma ca : Continuous (fun q : Y × SinhaCompact M n => A.act q.1 q.2) :=
  A.cl.subtype_mk _

lemma ae (y : Y) (x : Conf M n) :
    A.act y (emb x) = emb (A.actConf y x) :=
  Subtype.ext (A.onConf y x)

lemma cancel (B : Action Y M) (h : ∀ y x, B.f y (A.f y x) = x)
    (y : Y) (z : SinhaCompact M n) : B.act y (A.act y z) = z := by
  have c (D : Action Y M) : Continuous (D.act y (n := n)) :=
    D.ca.comp (continuous_const.prodMk continuous_id)
  refine congrFun (dense.equalizer ((c B).comp (c A)) continuous_id ?_) z
  funext x
  change B.act y (A.act y (emb x)) = emb x
  rw [A.ae, B.ae]
  exact congrArg emb (Subtype.ext (funext fun i => Subtype.ext (h y (x.val i))))

end Action
end
end OMA.Aux_mo_500383

open OMA.S_mo_500383 OMA.Aux_mo_500383

theorem OMA.solution : type_of% @OMA.S_mo_500383.main := by
  intro m n M a I
  let A : Action I.U M :=
    ⟨I.φ, I.ψ, I.continuous_φ, I.diff_φ, I.diff_ψ, I.continuous_fderiv_φ, I.ψ_φ, I.φ_mem⟩
  let B : Action I.U M :=
    ⟨I.ψ, I.φ, I.continuous_ψ, I.diff_ψ, I.diff_φ, I.continuous_fderiv_ψ, I.φ_ψ, I.ψ_mem⟩
  let F := {z : SinhaCompact M (n + 1) // pr1 z = a}
  let T := {z : SinhaCompact M (n + 1) // pr1 z ∈ I.U}
  let base : T → I.U := fun z => ⟨pr1 z.val, z.property⟩
  have cb : Continuous base := by
    unfold base pr1 T
    fun_prop
  have ha (y : I.U) (z : F) : pr1 (A.act y z.val) = y.val := by
    apply Subtype.ext
    change I.φ y (pr1 z.val).val = y.val.val
    rw [z.property, I.φ_base]
  let f : I.U × F → T := fun q =>
    ⟨A.act q.1 q.2.val, (ha q.1 q.2).symm ▸ q.1.property⟩
  let g : T → I.U × F := fun z =>
    (base z, ⟨B.act (base z) z.val, by
      apply Subtype.ext
      change I.ψ (base z) (base z).val.val = a.val
      rw [← I.φ_base (base z), I.ψ_φ]⟩)
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }, ha⟩
  · rintro ⟨y, z⟩
    have e : base (f (y, z)) = y := Subtype.ext (ha y z)
    refine Prod.ext e (Subtype.ext ?_)
    change B.act (base (f (y, z))) (A.act y z.val) = z.val
    rw [e]
    exact A.cancel B I.ψ_φ y z.val
  · intro z
    exact Subtype.ext (B.cancel A I.φ_ψ (base z) z.val)
  · exact (A.ca.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact cb.prodMk ((B.ca.comp (cb.prodMk continuous_subtype_val)).subtype_mk _)

