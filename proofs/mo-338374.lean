import OMAStatements.S_mo_338374
open OMA.S_mo_338374
namespace OMAAux_S_mo_338374
open SemidirectProduct

lemma peel_semi (K : GrpCat.{0}) (hK : HasSplitSeries K) :
    ∀ (H : GrpCat.{0}), HasSplitSeries H → ∀ φ : K →* MulAut H,
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hf hs =>
    intro H hH φ
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K) rightHom inr
      (fun k => rightHom_inr k) hf hs ?_
    refine HasSplitSeries.iso (G := H) ?_ hH
    exact (MonoidHom.ofInjective (inl_injective (φ := φ))).trans
      (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)
  | @iso K1 K2 e _ ih =>
    intro H hH φ
    refine HasSplitSeries.iso (G := GrpCat.of (H ⋊[φ.comp e.toMonoidHom] K1)) ?_ (ih H hH _)
    exact SemidirectProduct.congr (φ₁ := φ.comp e.toMonoidHom) (φ₂ := φ) (MulEquiv.refl H) e
      (fun k => by ext x; rfl)
  | @peel K S p s hs hf hsimp _ ih =>
    intro H hH φ
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := S) (p.comp rightHom) (inr.comp s)
      (fun k => hs k) hf hsimp ?_
    refine HasSplitSeries.iso (G := GrpCat.of (H ⋊[φ.comp p.ker.subtype] p.ker)) ?_ (ih H hH _)
    exact
      { toFun := fun x => ⟨⟨x.left, (x.right : K)⟩, x.right.2⟩
        invFun := fun y => ⟨(y.1 : H ⋊[φ] K).left, ⟨(y.1 : H ⋊[φ] K).right, y.2⟩⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl
        map_mul' := fun x y => rfl }

lemma gen_of (G : GrpCat.{0}) (h : HasSplitSeries G) : Generated G := by
  induction h with
  | simple G hf hs => exact Generated.simple G hf hs
  | iso e _ ih => exact Generated.iso e ih
  | @peel G S p s hs hf hsimp _ ih =>
    let N : Subgroup G := p.ker
    let φ : S →* MulAut N := (MulAut.conjNormal (H := N)).comp s
    have hS : Generated S := Generated.simple S hf hsimp
    refine Generated.iso (G := GrpCat.of (N ⋊[φ] S)) ?_
      (Generated.semidirect (H := GrpCat.of p.ker) φ ih hS)
    let f : N ⋊[φ] S →* G := SemidirectProduct.lift N.subtype s (fun g => by
      ext n
      simp [φ])
    have hf1 : ∀ x, f x = (x.left : G) * s x.right := fun x => rfl
    have hpn : ∀ n : N, p n = 1 := fun n => n.2
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro x hx
      rw [hf1] at hx
      have h1 := congrArg p hx
      rw [map_mul, hpn, one_mul, hs, map_one] at h1
      rw [h1, map_one, mul_one] at hx
      exact SemidirectProduct.ext (Subtype.ext hx) h1
    have hsur : Function.Surjective f := by
      intro g
      have hmem : g * (s (p g))⁻¹ ∈ N := by
        change p (g * (s (p g))⁻¹) = 1
        rw [map_mul, map_inv, hs, mul_inv_cancel]
      refine ⟨⟨⟨_, hmem⟩, p g⟩, ?_⟩
      rw [hf1]
      exact inv_mul_cancel_right _ _
    exact MulEquiv.ofBijective f ⟨hinj, hsur⟩
theorem main_aux : ∀ G : GrpCat.{0}, Generated G ↔ HasSplitSeries G  := by
  intro G
  refine ⟨fun h => ?_, gen_of G⟩
  induction h with
  | simple G hf hs => exact HasSplitSeries.simple G hf hs
  | iso e _ ih => exact HasSplitSeries.iso e ih
  | semidirect φ _ _ ih1 ih2 => exact peel_semi _ ih2 _ ih1 φ
end OMAAux_S_mo_338374

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by exact @OMAAux_S_mo_338374.main_aux
