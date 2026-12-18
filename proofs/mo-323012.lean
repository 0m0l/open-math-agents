import OMAStatements.S_mo_323012
import Mathlib

namespace W226

open CategoryTheory Simplicial Opposite Topology Metric Set

universe u

abbrev Bx : Set (Fin 1 → ℝ) := closedBall (0 : Fin 1 → ℝ) 1

abbrev X : Type u := ULift.{u} Bx

noncomputable def clamp (v : Fin 1 → ℝ) : Fin 1 → ℝ := fun i => max (-1) (min 1 (v i))

lemma clamp_mem (v : Fin 1 → ℝ) : clamp v ∈ Bx := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  simp only [clamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma abs_le_norm (v : Fin 1 → ℝ) : |v 0| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v 0

lemma norm_eq_abs (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  refine le_antisymm ?_ (abs_le_norm v)
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  rw [Subsingleton.elim i 0, Real.norm_eq_abs]

lemma clamp_eq {v : Fin 1 → ℝ} (hv : v ∈ Bx) : clamp v = v := by
  rw [mem_closedBall_zero_iff, norm_eq_abs, abs_le] at hv
  funext i
  rw [Subsingleton.elim i 0]
  simp only [clamp]
  rw [min_eq_right hv.2, max_eq_right hv.1]

lemma continuous_clamp : Continuous clamp := by
  unfold clamp; fun_prop

noncomputable def toX (v : Fin 1 → ℝ) : X.{u} := ULift.up ⟨clamp v, clamp_mem v⟩

lemma continuous_toX : Continuous toX.{u} :=
  continuous_uliftUp.comp (continuous_clamp.subtype_mk _)

noncomputable def ept (b : Bool) : X.{u} := toX (fun _ => if b then 1 else -1)

noncomputable def P1 : PartialEquiv (Fin 1 → ℝ) X.{u} where
  toFun := toX
  invFun y := y.down.1
  source := ball 0 1
  target := {y | y.down.1 ∈ ball (0 : Fin 1 → ℝ) 1}
  map_source' v hv := by
    show clamp v ∈ ball (0 : Fin 1 → ℝ) 1
    rwa [clamp_eq (ball_subset_closedBall hv)]
  map_target' y hy := hy
  left_inv' v hv := clamp_eq (ball_subset_closedBall hv)
  right_inv' y _ := by
    obtain ⟨⟨v, hv⟩⟩ := y
    exact congrArg ULift.up (Subtype.ext (clamp_eq hv))

def cell (n : ℕ) : Type u := match n with
  | 0 => ULift.{u} Bool
  | 1 => PUnit.{u+1}
  | _ + 2 => PEmpty.{u+1}

noncomputable def cmap (n : ℕ) (i : cell.{u} n) : PartialEquiv (Fin n → ℝ) X.{u} :=
  match n, i with
  | 0, b => PartialEquiv.single ![] (ept (ULift.down (b : ULift.{u} Bool)))
  | 1, _ => P1
  | _ + 2, i => PEmpty.elim i

lemma img0 (b : cell.{u} 0) : cmap 0 b '' ball 0 1 = {ept (ULift.down (b : ULift.{u} Bool))} := by
  ext y
  simp only [mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨v, -, rfl⟩; rfl
  · rintro rfl
    refine ⟨![], ?_, rfl⟩
    simp

lemma ept_val (b : Bool) : (ept.{u} b).down.1 0 = if b then 1 else -1 := by
  cases b <;> simp [ept, toX, clamp]

noncomputable def cw : CWComplex (univ : Set X.{u}) :=
  CWComplex.mkFinite univ cell cmap
    (by
      rw [Filter.eventually_atTop]
      refine ⟨2, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty))
    (fun n => match n with
      | 0 => (inferInstance : Finite (ULift.{u} Bool))
      | 1 => (inferInstance : Finite PUnit.{u+1})
      | _ + 2 => (inferInstance : Finite PEmpty.{u+1}))
    (fun n i => match n, i with
      | 0, _ => by simp [cmap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_toX.continuousOn
      | _ + 2, i => PEmpty.elim i)
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_subtype_val.comp continuous_uliftDown).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      match n, i, m, j with
      | 0, b, 0, b' =>
        simp only [Function.onFun]
        rw [img0, img0, disjoint_singleton]
        intro h
        apply hne
        have := congrArg (fun y : X => y.down.1 0) h
        simp only [ept_val] at this
        obtain ⟨b⟩ := b
        obtain ⟨b'⟩ := b'
        cases b <;> cases b' <;> first | rfl | (norm_num at this)
      | 0, b, 1, _ =>
        simp only [Function.onFun]
        rw [img0, disjoint_singleton_left]
        rintro ⟨v, hv, h⟩
        have h2 := congrArg (fun y : X => y.down.1 0) h
        change clamp v 0 = _ at h2
        rw [clamp_eq (ball_subset_closedBall hv), ept_val] at h2
        rw [mem_ball_zero_iff, norm_eq_abs, abs_lt] at hv
        split_ifs at h2 <;> linarith [hv.1, hv.2]
      | 1, _, 0, b =>
        simp only [Function.onFun]
        rw [img0, disjoint_singleton_right]
        rintro ⟨v, hv, h⟩
        have h2 := congrArg (fun y : X => y.down.1 0) h
        change clamp v 0 = _ at h2
        rw [clamp_eq (ball_subset_closedBall hv), ept_val] at h2
        rw [mem_ball_zero_iff, norm_eq_abs, abs_lt] at hv
        split_ifs at h2 <;> linarith [hv.1, hv.2]
      | 1, a, 1, a' => exact absurd rfl hne
      | _ + 2, i, _, _ => exact PEmpty.elim i
      | _, _, _ + 2, i => exact PEmpty.elim i)
    (fun n i => match n, i with
      | 0, _ => by
        intro v hv
        rw [Subsingleton.elim v 0, mem_sphere_zero_iff_norm, norm_zero] at hv
        exact absurd hv zero_ne_one
      | 1, _ => by
        intro v hv
        rw [mem_sphere_zero_iff_norm, norm_eq_abs] at hv
        simp only [mem_iUnion]
        refine ⟨0, Nat.zero_lt_one, ⟨decide (0 < v 0)⟩, ![], by simp, ?_⟩
        show ept _ = toX v
        unfold ept toX
        congr 2
        funext k
        rw [Subsingleton.elim k 0]
        simp only [clamp]
        rcases abs_eq (zero_le_one) |>.1 hv with h | h
        · simp [h] <;> norm_num
        · simp [h] <;> norm_num
      | _ + 2, i => PEmpty.elim i)
    (by
      refine eq_univ_of_forall fun y => ?_
      simp only [mem_iUnion]
      refine ⟨1, PUnit.unit, y.down.1, y.down.2, ?_⟩
      exact congrArg ULift.up (Subtype.ext (clamp_eq y.down.2)))

end W226

namespace W226

open CategoryTheory Simplicial Opposite Topology

universe u

abbrev R : TopCat.{u} := TopCat.of (ULift.{u} ℝ)

noncomputable def aff {m : ℕ} (a : Fin (m+1) → ℝ) : C(stdSimplex ℝ (Fin (m+1)), R.{u}) :=
  ⟨fun s => ULift.up (∑ i, s i * a i), continuous_uliftUp.comp (continuous_finsetSum _
    fun i _ => ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)⟩

lemma aff_apply {m : ℕ} (a : Fin (m+1) → ℝ) (s : stdSimplex ℝ (Fin (m+1))) :
    aff.{u} a s = ULift.up (∑ i, s i * a i) := rfl

lemma aff_map {m k : ℕ} (f : Fin (m+1) → Fin (k+1)) (a : Fin (k+1) → ℝ)
    (z : stdSimplex ℝ (Fin (m+1))) : aff.{u} a (stdSimplex.map f z) = aff.{u} (a ∘ f) z := by
  classical
  rw [aff_apply, aff_apply]
  congr 1
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => z i * a (f i))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

noncomputable def Θ (Z : TopCat.{u}) (φ : Z → ℝ) : TopCat.toSSet.obj Z ⟶ TopCat.toSSet.obj R.{u} where
  app n := TypeCat.ofHom fun σ => (R.toSSetObjEquiv n).symm
    (aff (fun i => φ (Z.toSSetObjEquiv n σ (stdSimplex.vertex i))))
  naturality n m f := by
    induction n using Opposite.rec with | op n => ?_
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨g, rfl⟩ : ∃ g : m ⟶ n, f = g.op := ⟨f.unop, rfl⟩
    ext σ
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    ext z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [aff_map]
    refine congrArg (fun a => (aff a z).down) (funext fun i => ?_)
    simp only [Function.comp_apply, TopCat.toSSetObjEquiv_naturality_apply, stdSimplex.map_vertex]

end W226

namespace W226

open CategoryTheory Simplicial Opposite Topology

universe u

lemma Θ_const (P Z : TopCat.{u}) (φ : Z → ℝ) (x : Z) :
    TopCat.toSSet.map (TopCat.const (X := P) x) ≫ Θ Z φ =
      TopCat.toSSet.map (TopCat.const (X := P) (Y := R.{u}) (ULift.up (φ x))) := by
  ext n σ
  apply (R.toSSetObjEquiv n).injective
  ext z
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply, Θ, TypeCat.ofHom_apply,
    Equiv.apply_symm_apply]
  rw [aff_apply]
  have : ∀ i, (Z.toSSetObjEquiv n ((TopCat.toSSet.map (TopCat.const (X := P) x)).app n σ))
      (stdSimplex.vertex i) = x := fun i => rfl
  simp only [this, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  rfl

end W226

universe u

open CategoryTheory in
theorem W226.no_eta (η : OMA.S_mo_323012.incl.{u} ⟶ OMA.S_mo_323012.realizedSingular.{u}) :
    False := by
  classical
  let φ : W226.X.{u} → ℝ := fun y => if y.down.1 = 0 then 1 else 0
  let XC : OMA.S_mo_323012.CWSpaces.{u} := ⟨TopCat.of W226.X.{u}, ⟨inferInstance, ⟨W226.cw⟩⟩⟩
  let PC : OMA.S_mo_323012.CWSpaces.{u} :=
    ⟨TopCat.of (ULift.{u} PUnit), ⟨inferInstance, ⟨inferInstance⟩⟩⟩
  let Ψ := SSet.toTop.map (W226.Θ (TopCat.of W226.X.{u}) φ) ≫ sSetTopAdj.counit.app W226.R.{u}
  have key : ∀ x : W226.X.{u}, (η.app XC ≫ Ψ) x = ULift.up (φ x) := by
    intro x
    let fx : PC ⟶ XC := ObjectProperty.homMk (TopCat.const (X := PC.obj) (Y := XC.obj) x)
    have hn := η.naturality fx
    have h1 := congrArg (fun g => (g ≫ Ψ) (ULift.up PUnit.unit)) hn
    simp only at h1
    have h2 : OMA.S_mo_323012.realizedSingular.map fx ≫ Ψ =
        sSetTopAdj.counit.app PC.obj ≫ TopCat.const (X := PC.obj) (Y := W226.R.{u}) (ULift.up (φ x)) := by
      have e : OMA.S_mo_323012.realizedSingular.map fx =
          SSet.toTop.map (TopCat.toSSet.map (TopCat.const (X := PC.obj) (Y := XC.obj) x)) := rfl
      rw [e, ← Category.assoc, ← Functor.map_comp, W226.Θ_const]
      exact sSetTopAdj.counit.naturality _
    rw [Category.assoc (η.app PC), h2] at h1
    exact h1
  have hc : Continuous (fun v : Fin 1 → ℝ => ((η.app XC ≫ Ψ) (W226.toX v)).down) :=
    continuous_uliftDown.comp ((η.app XC ≫ Ψ).hom.continuous.comp W226.continuous_toX)
  have hh : ∀ v, ((η.app XC ≫ Ψ) (W226.toX v)).down = φ (W226.toX v) := fun v => by
    rw [key]
  have hiv := (convex_univ : Convex ℝ (Set.univ : Set (Fin 1 → ℝ))).isPreconnected.intermediate_value
    (Set.mem_univ (fun _ => (1 : ℝ))) (Set.mem_univ 0) hc.continuousOn
  have h0 : φ (W226.toX 0) = 1 := by
    simp only [φ, W226.toX]
    rw [if_pos]
    funext i
    show max (-1) (min 1 (0:ℝ)) = 0
    norm_num
  have h1 : φ (W226.toX (fun _ => (1 : ℝ))) = 0 := by
    simp only [φ, W226.toX]
    rw [if_neg]
    intro h
    have := congrFun h 0
    change max (-1) (min 1 (1:ℝ)) = 0 at this
    norm_num at this
  rw [hh, hh, h0, h1] at hiv
  obtain ⟨v, -, hv⟩ := hiv (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  simp only at hv
  rw [hh] at hv
  simp only [φ] at hv
  split_ifs at hv <;> norm_num at hv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323012.main) := by
  rintro ⟨η, -⟩
  exact W226.no_eta η
