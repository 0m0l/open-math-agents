import OMAStatements.S_mo_302796
import Mathlib

-- Problem: mo-302796
-- Upstream: https://mathoverflow.net/questions/302796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_302796
open OMA.S_mo_302796
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma restore (p : Cov (E × ℝ)) : extendCov (restrictCov p) (p (0, 1)) = p := by
  apply ContinuousLinearMap.ext
  rintro ⟨x,t⟩
  have h := p.map_add (x,0) (t • ((0,1) : E × ℝ))
  rw [map_smul] at h
  simpa [extendCov, restrictCov, mul_comm] using h.symm

lemma splitCov (p : Cov E) (r : ℝ) :
    (restrictCov (extendCov p r), extendCov p r (0,1)) = (p,r) := by
  apply Prod.ext
  · ext x
    simp [restrictCov, extendCov]
  · simp [extendCov]

lemma forms (j v w : Jet E) :
    exterior contact j v w = w.2.1 v.1 - v.2.1 w.1 ∧
    exterior liouville j v w = -exterior contact j v w := by
  let L : Jet E → Jet E →L[ℝ] ℝ := fun a =>
    ((ContinuousLinearMap.apply ℝ ℝ a.1).comp
      (ContinuousLinearMap.fst ℝ (Cov E) ℝ)).comp
      (ContinuousLinearMap.snd ℝ E (Cov E × ℝ))
  have dl (a : Jet E) : HasFDerivAt (fun y => liouville y a) (L a) j :=
    (L a).hasFDerivAt
  have dc (a : Jet E) : HasFDerivAt (fun y => contact y a) (-(L a)) j := by
    exact (dl a).const_sub a.2.2
  unfold exterior
  rw [(dc w).fderiv, (dc v).fderiv, (dl w).fderiv, (dl v).fderiv]
  constructor <;> simp [L] <;> ring

lemma ambient [FiniteDimensional ℝ E] {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Ω : W ≃ₗ[ℝ] Module.Dual ℝ W) (i : (E × ℝ) →ₗ[ℝ] W)
    (hi : Function.Injective i)
    (h : ∀ w, (∀ v, Ω w (i v) = 0) ↔ w ∈ LinearMap.range i) :
    ∃ e : (W ⧸ LinearMap.range i) ≃ₗ[ℝ] Cov (E × ℝ),
      ∀ w v, e (Submodule.Quotient.mk w) v = Ω w (i v) := by
  let f := i.dualMap.comp Ω.toLinearMap
  have hk : LinearMap.range i = LinearMap.ker f := by
    ext w
    rw [LinearMap.mem_ker, ← h]
    exact ⟨fun hw => LinearMap.ext hw, fun hw v => DFunLike.congr_fun hw v⟩
  have hs : Function.Surjective f := by
    obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    intro p
    refine ⟨Ω.symm (p.comp g), ?_⟩
    change i.dualMap (Ω _) = p
    rw [Ω.apply_symm_apply]
    change p.comp (g.comp i) = p
    rw [hg]
    rfl
  exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivOfSurjective hs)).trans LinearMap.toContinuousLinearMap,
    fun _ _ => rfl⟩

end OMA.Aux_mo_302796

open Filter Topology OMA.S_mo_302796 OMA.Aux_mo_302796

theorem OMA.solution : type_of% @OMA.S_mo_302796.main := by
  intro E _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let e : Cov (E × ℝ) ≃ₗ[ℝ] Cov E × ℝ :=
      { toFun := fun p => (restrictCov p, p (0,1))
        invFun := fun z => extendCov z.1 z.2
        left_inv := restore
        right_inv := fun z => splitCov z.1 z.2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨⟨x,t⟩,p⟩
    change t = 0 ↔ _
    constructor
    · rintro rfl
      refine ⟨(x,restrictCov p,p (0,1)), by simp [includeJet, restore], ?_⟩
      rintro ⟨y,a,r⟩ h
      simp only [includeJet, Prod.mk.injEq] at h
      obtain ⟨⟨rfl,_⟩,rfl⟩ := h
      exact congrArg (Prod.mk y) (splitCov a r).symm
    · rintro ⟨j,h,_⟩
      exact (congrArg (fun q : Cot E => q.1.2) h).symm
  · intro L
    let n : Cot E := ((0,1),0)
    constructor
    · intro h
      refine ⟨L n, fun v => ?_, fun c hc => ?_⟩
      · have hv := h (v - v.1.2 • n) (by simp [n])
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm] at hv
        exact hv
      · simpa [n] using (hc n).symm
    · rintro ⟨c,hc,_⟩ v hv
      rw [hc, hv, mul_zero]
  · intro g hg k
    constructor
    · intro h
      exact hg k (by simpa using h ((0,0),k) rfl)
    · rintro rfl v hv
      simp [hv]
  · intro F x hd hn hx hs
    let P := (ContinuousLinearMap.snd ℝ E ℝ).comp
      (ContinuousLinearMap.fst ℝ (E × ℝ) (Cov (E × ℝ)))
    have hm : IsLocalMin (P ∘ F) x := by
      change ∀ᶠ y in 𝓝 x, (F x).1.2 ≤ (F y).1.2
      rwa [hx]
    have hz := hm.fderiv_eq_zero
    rw [(P.hasFDerivAt.comp x hd.hasFDerivAt).fderiv] at hz
    obtain ⟨v,hv⟩ := hs ((0,1),0)
    have hh := DFunLike.congr_fun hz v
    rw [ContinuousLinearMap.comp_apply, hv] at hh
    exact one_ne_zero (show (1 : ℝ) = 0 from hh)
  · intro j
    refine ⟨fun v => ?_, forms j, fun v => ?_, ?_, ?_⟩
    · simp [includeJet, extendCov, liouville]
    · constructor
      · intro h
        have hh (w : Jet E) := (forms j v w).1.symm.trans (h w)
        constructor
        · apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
          intro p
          simpa using hh (0,p,0)
        · apply ContinuousLinearMap.ext
          intro x
          simpa using hh (x,0,0)
      · rintro ⟨hx,hp⟩ w
        rw [(forms j v w).1, hx, hp]
        simp
    · simp [contact, liouville]
    · simp [liouville]
  · intro W _ _ Ω _ i hi h
    exact ambient Ω i hi h
