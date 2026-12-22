import OMAStatements.S_mo_487506
import Mathlib

-- Problem: mo-487506
-- Upstream: https://mathoverflow.net/questions/487506
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_487506

namespace OMA.Aux_mo_487506
variable {H G : Type} [Group H] [Group G]

lemma unitAct (φ : H →* G) : conjHom 1 φ = φ := by
  ext h
  change 1 * φ h * (1 : G)⁻¹ = φ h
  simp

lemma mulAct (a b : G) (φ : H →* G) :
    conjHom (a * b) φ = conjHom a (conjHom b φ) := by
  ext h
  change a * b * φ h * (a * b)⁻¹ = a * (b * φ h * b⁻¹) * a⁻¹
  simp only [mul_inv_rev, mul_assoc]

lemma criterion (φ ψ : H →* G) (g : G) :
    isNatIsoBH φ ψ g ↔ conjHom g φ = ψ := by
  constructor
  · intro e
    ext h
    exact mul_inv_eq_iff_eq_mul.mpr (e h)
  · intro e h
    apply mul_inv_eq_iff_eq_mul.mp
    exact DFunLike.congr_fun e h

lemma composeIso (φ ψ χ : H →* G) (a b : G)
    (p : isNatIsoBH φ ψ a) (q : isNatIsoBH ψ χ b) : isNatIsoBH φ χ (b * a) := by
  intro h
  rw [mul_assoc, p h, ← mul_assoc, q h, mul_assoc]

end OMA.Aux_mo_487506

open OMA.Aux_mo_487506

theorem OMA.solution : type_of% @OMA.S_mo_487506.main := by
  constructor
  · intro H G _ _
    refine ⟨unitAct, mulAct, criterion, fun φ => (criterion _ _ _).mpr (unitAct φ),
      composeIso, ?_⟩
    intro φ ψ g e
    rw [criterion] at e ⊢
    rw [← e, ← mulAct, inv_mul_cancel, unitAct]
  intro Obj Mor idM comp idcomp H G _ _ resH resG rid rc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T g Φ p U V f u h
    simp only [presheafConj, conjHom, MonoidHom.coe_mk, OneHom.coe_mk,
      map_mul, map_inv, rc, p U V f u h]
  · intro T Φ
    funext U f
    simp only [presheafConj, map_one, unitAct]
  · intro T a b Φ
    funext U f
    simp only [presheafConj, map_mul, mulAct]
  · intro T T' v g Φ
    funext U f
    simp only [restrictPresheafHom, presheafConj, rc]
  · intro T Φ Ψ
    have recover (η : ∀ U, Mor U T → G U) (p : isPrestackMor2 comp resG T Φ Ψ η)
        (U : Obj) (f : Mor U T) : resG U T f (η T (idM T)) = η U f := by
      rw [p.1 T U (idM T) f, idcomp]
    refine ⟨?_, ?_, rid T, recover⟩
    · intro g e
      refine ⟨fun U V f u => rc V U T f u g, ?_⟩
      intro U f
      exact (criterion _ _ _).mpr (congrFun (congrFun e U) f)
    · intro η p
      funext U f
      unfold presheafConj
      rw [recover η p U f]
      exact (criterion _ _ _).mp (p.2 U f)
  · intro T Φ Ψ Χ η θ p q
    constructor
    · intro U V f u
      rw [map_mul, q.1 U V f u, p.1 U V f u]
    · intro U f
      exact composeIso _ _ _ _ _ (p.2 U f) (q.2 U f)
