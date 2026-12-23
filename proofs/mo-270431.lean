import OMAStatements.S_mo_270431
import Mathlib.LinearAlgebra.Prod

open OMA.S_mo_270431
open TopologicalSpace
open scoped Distributions

namespace OMA.P_mo_270431

variable {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]

theorem green_iff {P : D} {δ G : Kern Ω} (hδ : Diagonal δ) :
    Green P G ↔ P • G = δ := by
  constructor
  · intro h
    apply DFunLike.ext
    intro f
    apply DFunLike.ext
    intro g
    exact (h f g).trans (hδ f g).symm
  · intro h f g
    rw [h]
    exact hδ f g

theorem ring_value (F : D →ₗ[D] Kern Ω) (q : D) : F q = q • F 1 := by
  conv_lhs => rw [← mul_one q, ← smul_eq_mul]
  exact F.map_smul q 1

theorem prod_value (F : (Kern Ω × D) →ₗ[D] Kern Ω)
    (u : Kern Ω) (q : D) : F (u, q) = F (u, 0) + q • F (0, 1) := by
  have hsum : (u, q) = (u, 0) + ((0, q) : Kern Ω × D) := by simp
  have hsmul : ((0, q) : Kern Ω × D) = q • ((0, 1) : Kern Ω × D) := by
    simp [smul_eq_mul]
  conv_lhs => rw [hsum, map_add, hsmul, map_smul]

theorem retraction_iff (P : D) (δ G : Kern Ω) :
    P • G = δ ↔ ∃! r, Retracts P δ G r := by
  constructor
  · intro h
    let F : (Kern Ω × D) →ₗ[D] Kern Ω :=
      LinearMap.id.coprod (LinearMap.toSpanSingleton D (Kern Ω) G)
    have hF (u : Kern Ω) (q : D) : F (u, q) = u + q • G := rfl
    have hz : F (δ, -P) = 0 := by rw [hF, neg_smul, h, add_neg_cancel]
    let r := Submodule.liftQSpanSingleton (δ, -P) F hz
    have hr (u : Kern Ω) (q : D) : r ((Rel P δ).mkQ (u, q)) = u + q • G :=
      hF u q
    refine ⟨r, ⟨fun u => ?_, ?_⟩, ?_⟩
    · rw [hr, zero_smul, add_zero]
    · rw [hr, one_smul, zero_add]
    · intro s hs
      apply LinearMap.ext
      intro x
      obtain ⟨⟨u, q⟩, rfl⟩ := (Rel P δ).mkQ_surjective x
      change (s.comp (Rel P δ).mkQ) (u, q) = _
      rw [prod_value]
      change s ((Rel P δ).mkQ (u, 0)) + q • s ((Rel P δ).mkQ (0, 1)) = _
      rw [hs.1, hs.2, hr]
  · rintro ⟨r, hr, _⟩
    have hz : (Rel P δ).mkQ (δ, -P) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (by simp))
    have hv := prod_value (r.comp (Rel P δ).mkQ) δ (-P)
    change r ((Rel P δ).mkQ (δ, -P)) =
      r ((Rel P δ).mkQ (δ, 0)) + (-P) • r ((Rel P δ).mkQ (0, 1)) at hv
    rw [hz, map_zero, hr.1, hr.2, neg_smul, ← sub_eq_add_neg] at hv
    exact (sub_eq_zero.mp hv.symm).symm

theorem ambiguity_iff (P : D) (δ G H : Kern Ω) (hG : P • G = δ) :
    P • H = δ ↔ ∃! f : (D ⧸ Cyclic P) →ₗ[D] Kern Ω,
      H = G + f ((Cyclic P).mkQ 1) := by
  constructor
  · intro hH
    let F := LinearMap.toSpanSingleton D (Kern Ω) (H - G)
    have hz : F P = 0 := by
      change P • (H - G) = 0
      rw [smul_sub, hH, hG, sub_self]
    let f := Submodule.liftQSpanSingleton P F hz
    have hf : f ((Cyclic P).mkQ 1) = H - G := one_smul D _
    refine ⟨f, ?_, ?_⟩
    · change H = G + f ((Cyclic P).mkQ 1)
      rw [hf, add_comm G, sub_add_cancel]
    · intro s hs
      apply LinearMap.ext
      intro x
      obtain ⟨q, rfl⟩ := (Cyclic P).mkQ_surjective x
      change (s.comp (Cyclic P).mkQ) q = (f.comp (Cyclic P).mkQ) q
      rw [ring_value (s.comp _), ring_value (f.comp _)]
      change q • s ((Cyclic P).mkQ 1) = q • f ((Cyclic P).mkQ 1)
      rw [hf, hs, add_sub_cancel_left]
  · rintro ⟨f, hH, _⟩
    have hz : (Cyclic P).mkQ P = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (by simp))
    have hv := ring_value (f.comp (Cyclic P).mkQ) P
    change f ((Cyclic P).mkQ P) = P • f ((Cyclic P).mkQ 1) at hv
    rw [hz, map_zero] at hv
    rw [hH, smul_add, hG, ← hv, add_zero]

end OMA.P_mo_270431

theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  intro D _ Ω _ P δ hδ
  open OMA.P_mo_270431 in
    exact ⟨fun G => green_iff hδ |>.trans (retraction_iff P δ G),
      fun G hG H => green_iff hδ |>.trans (ambiguity_iff P δ G H (green_iff hδ |>.mp hG))⟩
