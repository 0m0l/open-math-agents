import OMAStatements.S_mo_306116
import Mathlib

-- Problem: mo-306116
-- Upstream: https://mathoverflow.net/questions/306116
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_306116
namespace OMA.Aux_mo_306116

lemma constant : omega0R4 ≤ constSmoothFunR4 := by
  rintro g ⟨β, hb, he⟩
  have hd := (show ContDiff ℝ ⊤ g.val from g.property).differentiable (by simp)
  have hz := extDeriv_extDeriv hb (by simp)
  rw [he] at hz
  apply is_const_of_fderiv_eq_zero hd
  intro x
  apply ContinuousLinearMap.ext
  intro v
  have ev (w : Fin 2 → R4) : stdSympForm w =
      w 0 0 * w 1 1 - w 0 1 * w 1 0 + (w 0 2 * w 1 3 - w 0 3 * w 1 2) := rfl
  have H (u a b : R4) := DFunLike.congr_fun (congrFun hz x) ![u,a,b]
  have h1 := H v ![1,0,0,0] ![0,1,0,0]
  have h2 := H ![1,0,0,0] ![0,0,1,0] ![0,0,0,1]
  have h3 := H ![0,1,0,0] ![0,0,1,0] ![0,0,0,1]
  simp only [extDeriv, fderiv_smul_const (hd x) stdSympForm,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, ev] at h1 h2 h3
  simp [Fin.removeNth, Fin.succAbove] at h1 h2 h3
  simpa [h2, h3] using h1

lemma infinite : ¬ Module.Finite ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4)) := by
  rw [sup_eq_left.mpr constant]
  intro hf
  let F : Polynomial ℝ →ₗ[ℝ] smoothFunR4 :=
    { toFun := fun p => ⟨fun x => x 1 * p.eval (x 0), by
        change ContDiff ℝ ⊤ (fun x : R4 => x 1 * p.eval (x 0))
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simpa [mul_add] using hp.add hq
        | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop⟩
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [Polynomial.eval_smul]; ring }
  apply Polynomial.not_finite (R := ℝ)
  apply Module.Finite.of_injective (constSmoothFunR4.mkQ.comp F)
  intro p q h
  have hh := (Submodule.Quotient.eq constSmoothFunR4 (x := F p) (y := F q)).mp h
  apply Polynomial.funext
  intro r
  simpa [F, sub_eq_zero] using hh ![r,1,0,0] 0

end OMA.Aux_mo_306116

open OMA.Aux_mo_306116

theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  refine ⟨?_, constant, infinite⟩
  intro Ω _ _ d w dd law ω hw k
  let A := omegaSubmodule d w ω k
  let Z := omegaCocycles d w ω (k+1)
  let K := LinearMap.ker (d (k+1))
  let B := (Submodule.map (d k) A).comap Z.subtype
  let C := (LinearMap.range (d k)).comap K.subtype
  have dz (a : Ω k) : d k a ∈ Z := by
    refine ⟨⟨w a ω, ?_⟩, dd k a⟩
    rw [law k 2 a ω, hw, map_zero, smul_zero, add_zero]
    rfl
  refine ⟨fun a _ => (dz a).1, ?_⟩
  let f := B.mkQ.comp ((d k).codRestrict Z dz)
  have fk : LinearMap.ker (d k) ⊔ A ≤ LinearMap.ker f := by
    apply sup_le
    · intro a ha
      apply Submodule.Quotient.mk_eq_zero B |>.mpr
      exact ⟨0, A.zero_mem, (map_zero _).trans (LinearMap.mem_ker.mp ha).symm⟩
    · intro a ha
      apply Submodule.Quotient.mk_eq_zero B |>.mpr
      exact ⟨a, ha, rfl⟩
  let j : Z →ₗ[ℝ] K := Z.subtype.codRestrict K (fun a => a.property.2)
  have jk : B ≤ LinearMap.ker (C.mkQ.comp j) := by
    rintro a ⟨b, _, hb⟩
    exact (Submodule.Quotient.mk_eq_zero C).mpr ⟨b, hb⟩
  let i := (LinearMap.ker (d k) ⊔ A).liftQ f fk
  let p := B.liftQ (C.mkQ.comp j) jk
  refine ⟨i, p, ?_, ?_, fun _ => rfl, ?_⟩
  · intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        intro h
        obtain ⟨t, ht, he⟩ := (Submodule.Quotient.eq B
          (x := ⟨d k a, dz a⟩) (y := ⟨d k b, dz b⟩)).mp h
        change d k t = d k a - d k b at he
        apply (Submodule.Quotient.eq _).mpr
        exact Submodule.mem_sup.mpr ⟨a - b - t, LinearMap.mem_ker.mpr
          (by rw [map_sub, map_sub, he, sub_self]), t, ht, sub_add_cancel _ _⟩
  · ext x
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      constructor
      · rintro ⟨y, hy⟩
        rw [← hy]
        clear hy
        induction y using Submodule.Quotient.induction_on with
        | _ b =>
          exact (Submodule.Quotient.mk_eq_zero C (x := j ⟨d k b, dz b⟩)).mpr ⟨b, rfl⟩
      · intro h
        obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero C (x := j a)).mp h
        exact ⟨Submodule.Quotient.mk b, congrArg (Submodule.Quotient.mk (p := B))
          (show (⟨d k b, dz b⟩ : Z) = a from Subtype.ext hb)⟩
  · intro c
    constructor
    · rintro ⟨y, rfl⟩ a ha
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        obtain ⟨t, ht⟩ := (Submodule.Quotient.eq C (x := a) (y := j b)).mp ha
        change d k t = a.val - b.val at ht
        have h := (omegaSubmodule d w ω (k+1)).add_mem (dz t).1 b.property.1
        rw [ht, sub_add_cancel] at h
        exact h
    · intro h
      induction c using Submodule.Quotient.induction_on with
      | _ a =>
        exact ⟨Submodule.Quotient.mk (⟨a.val, h a rfl, a.property⟩ : Z), rfl⟩
