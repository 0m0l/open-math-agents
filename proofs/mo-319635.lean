import OMAStatements.S_mo_319635
import Mathlib.Algebra.Category.ModuleCat.EpiMono

open OMA.S_mo_319635
open CategoryTheory Polynomial CliffordAlgebra

namespace OMA.P_mo_319635

noncomputable abbrev p : K[X] := X ^ 2 - C parameter

lemma irreduc : Irreducible p := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show p.natDegree = 2 from natDegree_X_pow_sub_C]
    decide
  · intro x hx
    have h : x * x = parameter := by
      simpa [p, IsRoot, pow_two, sub_eq_zero] using hx
    have hn : x ≠ 0 := by
      intro hz
      have : parameter = 0 := by simpa [hz] using h.symm
      exact RatFunc.X_ne_zero this
    have hd := congrArg RatFunc.intDegree h
    rw [RatFunc.intDegree_mul hn hn, show parameter.intDegree = 1 from RatFunc.intDegree_X] at hd
    omega

lemma iota_one (x : K) :
    CliffordAlgebra.ι (rankOne K parameter) x = x • CliffordAlgebra.ι (rankOne K parameter) 1 := by
  rw [← map_smul]
  simp

noncomputable instance : CommRing (CliffordAlgebra (rankOne K parameter)) where
  mul_comm x y := by
    change Commute x y
    induction x using CliffordAlgebra.induction with
    | algebraMap r => exact Algebra.commutes r y
    | add a b ha hb => exact ha.add_left hb
    | mul a b ha hb => exact ha.mul_left hb
    | ι a =>
      induction y using CliffordAlgebra.induction with
      | algebraMap r => exact (Algebra.commutes r _).symm
      | add b c hb hc => exact hb.add_right hc
      | mul b c hb hc => exact hb.mul_right hc
      | ι b =>
        rw [iota_one a, iota_one b]
        exact ((Commute.refl _).smul_left a).smul_right b

noncomputable def fieldEquiv : CliffordAlgebra (rankOne K parameter) ≃ₐ[K] AdjoinRoot p := by
  let z := AdjoinRoot.root p
  have hz : z * z = algebraMap K (AdjoinRoot p) parameter := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p, z, pow_two, sub_eq_zero, AdjoinRoot.algebraMap_eq] using h
  let f : CliffordAlgebra (rankOne K parameter) →ₐ[K] AdjoinRoot p :=
    CliffordAlgebra.lift _ ⟨LinearMap.toSpanSingleton K _ z, fun x => by
      change (x • z) * (x • z) = algebraMap K _ (parameter * (x*x))
      rw [smul_mul_smul_comm, hz, Algebra.smul_def, ← map_mul, mul_comm (x*x)]⟩
  let t := CliffordAlgebra.ι (rankOne K parameter) 1
  have ht : t * t = algebraMap K _ parameter := by
    rw [CliffordAlgebra.ι_sq_scalar]
    congr 1
    change parameter * (1 * 1) = parameter
    simp
  let g : AdjoinRoot p →ₐ[K] CliffordAlgebra (rankOne K parameter) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId K _) t (by
      simp [p, pow_two, ht])
  have hf : f t = z := by
    change CliffordAlgebra.lift _ _ (CliffordAlgebra.ι _ 1) = z
    rw [CliffordAlgebra.lift_ι_apply]
    exact LinearMap.toSpanSingleton_apply_one _ _ z
  have hg : g z = t := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  apply AlgEquiv.ofAlgHom f g
  · apply AdjoinRoot.algHom_ext
    change f (g z) = z
    rw [hg, hf]
  · apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change g (f (CliffordAlgebra.ι (rankOne K parameter) x)) = _
    have hx : CliffordAlgebra.ι (rankOne K parameter) x = x • t := by
      rw [← map_smul]
      simp [t]
    rw [hx, map_smul, map_smul, hf, hg]
    exact hx.symm

lemma noEquiv (L : Type) [Field L] :
    IsEmpty (ModuleCat.{0} (DualNumber K) ≌ ModuleCat.{0} L) := by
  classical
  constructor
  intro e
  let D := DualNumber K
  let a : D := DualNumber.eps
  let U : Submodule D D := LinearMap.range (LinearMap.mulRight D a)
  let i : ModuleCat.of D U ⟶ ModuleCat.of D D := ModuleCat.ofHom U.subtype
  haveI : Mono i := by
    apply (ModuleCat.mono_iff_injective i).mpr
    exact Subtype.val_injective
  haveI : Mono (e.functor.map i) := inferInstance
  obtain ⟨r, hr⟩ := (e.functor.map i).hom.exists_leftInverse_of_injective
    (ModuleCat.ker_eq_bot_of_mono _)
  let s := e.functor.preimage (ModuleCat.ofHom r)
  have hs : i ≫ s = 𝟙 _ := by
    apply e.functor.map_injective
    rw [Functor.map_comp, Functor.map_preimage, CategoryTheory.Functor.map_id]
    apply ModuleCat.hom_ext
    exact hr
  let v : U := ⟨a, ⟨1, one_mul a⟩⟩
  have hv : s.hom a = v := by
    have h := congrArg (fun f : ModuleCat.of D U ⟶ ModuleCat.of D U => f.hom v) hs
    exact h
  have hann : a • s.hom (1 : D) = 0 := by
    apply Subtype.ext
    obtain ⟨b, hb⟩ := (s.hom (1 : D)).property
    change b * a = ↑(s.hom (1 : D)) at hb
    change a * ↑(s.hom (1 : D)) = 0
    rw [← hb]
    change (DualNumber.eps : D) * (b * DualNumber.eps) = 0
    rw [← mul_assoc, (DualNumber.commute_eps_left b).eq, mul_assoc, DualNumber.eps_mul_eps, mul_zero]
  have hzero : s.hom a = 0 := by
    have h := s.hom.map_smul a (1 : D)
    rw [smul_eq_mul, mul_one, hann] at h
    exact h
  have ha : a = 0 := congrArg Subtype.val (hv.symm.trans hzero)
  have hh := congrArg TrivSqZeroExt.snd ha
  simpa [a, D] using hh

end OMA.P_mo_319635

open OMA.P_mo_319635

theorem OMA.solution : type_of% @OMA.S_mo_319635.main := by
  classical
  constructor
  · constructor
    · have htwo : (2 : K) = 0 := by
        have h : (2 : ZMod 2) = 0 := by decide
        calc
          (2 : K) = RatFunc.C (2 : ZMod 2) := (map_ofNat RatFunc.C 2).symm
          _ = 0 := by rw [h, map_zero]
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, rankOne]
      change 0 * ((x+y)*(x+y)) - 0 * (x*x) - 0 * (y*y) =
        parameter * ((x+y)*(x+y)) - parameter * (x*x) - parameter * (y*y)
      have hxy : (x+y)*(x+y) = x*x + y*y := by
        calc
          _ = x*x + y*y + 2*x*y := by ring
          _ = _ := by rw [htwo]; simp
      rw [hxy]
      ring
    · constructor
      intro e
      letI : Fact (Irreducible p) := ⟨irreduc⟩
      have hq : rankOne K 0 = 0 := by simp [rankOne]
      have e0 : CliffordAlgebra (rankOne K 0) ≃ₐ[K] DualNumber K := hq ▸ CliffordAlgebraDualNumber.equiv
      let e1 := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e0.symm.toRingEquiv
      let e2 := ModuleCat.restrictScalarsEquivalenceOfRingEquiv fieldEquiv.symm.toRingEquiv
      exact (noEquiv (AdjoinRoot p)).false (e1.symm.trans (e.trans e2))
  · intro F V M _ _ _ _ _ q hu
    refine ⟨(CliffordAlgebra.lift (-q)).symm.trans ?_⟩
    exact Equiv.subtypeEquivRight (fun f => CliffordAlgebra.forall_mul_self_eq_iff hu f)
