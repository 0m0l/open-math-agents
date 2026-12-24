import OMAStatements.S_mo_234584
open scoped Manifold ContDiff Topology
open OMA.S_mo_234584
noncomputable section
namespace Detect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} (f : C(X,Y)) (h : f x = y) {N : Type}

def pushLoop (p : GenLoop N X x) (h : f x = y) : GenLoop N Y y :=
  ⟨f.comp p.val, fun t ht => (congrArg f (p.property t ht)).trans h⟩

def push (h : f x = y) (n : ℕ) : π_ (n+1) X x →* π_ (n+1) Y y where
  toFun := Quotient.map (fun p => pushLoop f p h)
    (fun _ _ hp => ContinuousMap.HomotopicRel.comp_continuousMap hp f)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro t
    exact h
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    refine Eq.trans (congrArg (Quotient.map (fun p => pushLoop f p h)
      (fun _ _ hp => ContinuousMap.HomotopicRel.comp_continuousMap hp f))
      (HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := p) (q := q))) ?_
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := (0 : Fin (n+1)))
      (p := pushLoop f p h) (q := pushLoop f q h)).symm
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro t
    simp only [pushLoop, GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split <;> rfl

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def ev (a : M) : C(Diff I M, M) where
  toFun d := d a
  continuous_toFun := by
    have hc : Continuous[⨅ k, orderTop I M k, inferInstance] (fun g : M → M => g a) := by
      apply continuous_iInf_dom (i := 0)
      rw [orderTop]
      apply continuous_def.mpr
      intro U hU
      apply TopologicalSpace.isOpen_generateFrom_of_mem
      refine ⟨{a}, U, isCompact_singleton, hU, ?_⟩
      ext g
      simp [Set.MapsTo]
    exact @Continuous.comp (Diff I M) (M → M) M _ (⨅ k, orderTop I M k) _ (fun d : Diff I M => (d : M → M)) (fun g => g a) hc continuous_induced_dom

lemma detect (a : M) (n : ℕ) :
    Evaluates I a n (push (ev I a) (x := base I M) (y := a) rfl n) := by
  intro p
  exact ⟨pushLoop (ev I a) p rfl, fun _ => rfl, rfl⟩

lemma circle : Nontrivial (π_ 1 Circle 1) := by
  let : Nontrivial (AddSubgroup.zmultiples (2 * Real.pi)) := by
    refine ⟨⟨⟨_, AddSubgroup.mem_zmultiples (2 * Real.pi)⟩, 0, fun h => ?_⟩⟩
    have he : 2 * Real.pi = 0 := congrArg Subtype.val h
    exact (by positivity : 2 * Real.pi ≠ 0) he
  let : Nontrivial (FundamentalGroup Circle 1) :=
    (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_surjective
      (x := (1 : Circle)) ⟨0, Circle.exp_zero⟩).nontrivial
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := Circle) (x := 1)).surjective.nontrivial

set_option maxHeartbeats 1200000 in
lemma familyTangent (F : Circle → M → M)
    (hF : ContMDiff ((𝓡 1).prod I) I ∞ (Function.uncurry F)) :
    ContMDiff ((𝓡 1).prod I.tangent) I.tangent ∞
      (fun z : Circle × TangentBundle I M => tangentMap I I (F z.1) z.2) := by
  have hz : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (Bundle.zeroSection _ (TangentSpace (𝓡 1) : Circle → Type)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type)
  have ht := hF.contMDiff_tangentMap (m := ∞) (by simp)
  convert ht.comp (contMDiff_equivTangentBundleProd_symm.comp
    ((hz.comp contMDiff_fst).prodMk contMDiff_snd)) using 1
  funext z
  have hc : MDifferentiable I ((𝓡 1).prod I) (fun u : M => (z.1, u)) :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have he := congrFun (tangentMap_comp (hF.mdifferentiable (by simp)) hc) z.2
  simp only [Function.comp_apply, tangentMap_prod_right] at he
  exact he

set_option maxHeartbeats 1200000 in
lemma family (F : Circle → M → M)
    (hF : ContMDiff ((𝓡 1).prod I) I ∞ (Function.uncurry F)) (k : ℕ) :
    Continuous[inferInstance, orderTop I M k] F := by
  induction k generalizing E H M with
  | zero =>
    rw [orderTop, continuous_generateFrom_iff]
    rintro _ ⟨K, U, hK, hU, rfl⟩
    let G : Circle → C(M,M) := fun c => ⟨F c,
      hF.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G hF.continuous
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage hG
  | succ k ih =>
    rw [orderTop, continuous_induced_rng]
    exact ih I.tangent _ (familyTangent I F hF)

def rot (c : Circle) : Diff model Cyl where
  toFun z := (c * z.1, z.2)
  invFun z := (c⁻¹ * z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd

def rotations : C(Circle, Diff model Cyl) where
  toFun := rot
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_iInf_rng.mpr
    intro k
    apply family model
    exact (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

lemma rot_one : rotations 1 = base model Cyl := by
  apply Diffeomorph.ext
  intro z
  change ((1 : Circle) * z.1, z.2) = z
  simp

def project : C(Cyl, Circle) := ⟨Prod.fst, continuous_fst⟩

lemma retract (a : π_ 1 Circle 1) :
    push project (x := pt) (y := 1) rfl 0
      (push (ev model pt) (x := base model Cyl) (y := pt) rfl 0
        (push rotations rot_one 0 a)) = a := by
  induction a using Quotient.inductionOn with
  | _ p =>
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro t
    exact mul_one (p t)

end Detect
open Detect

theorem OMA.solution : type_of% @OMA.S_mo_234584.main := by
  refine ⟨?_, not_compactSpace_iff.mpr inferInstance, ?_⟩
  · intro E H _ _ _ I M _ _ _ x n
    exact ⟨_, detect I x n⟩
  · let : Nontrivial (π_ 1 Circle 1) := circle
    obtain ⟨a, ha⟩ := exists_ne (1 : π_ 1 Circle 1)
    let b := push rotations rot_one 0 a
    let φ := push (ev model pt) (x := base model Cyl) (y := pt) rfl 0
    have hb : φ b ≠ 1 := by
      intro he
      apply ha
      rw [← retract a]
      change push project (x := pt) (y := 1) rfl 0 (φ b) = 1
      rw [he, map_one]
    exact ⟨⟨⟨b, 1, fun h => hb ((congrArg φ h).trans φ.map_one)⟩⟩,
      φ, detect model pt 0, b, hb⟩
