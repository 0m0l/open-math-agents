import OMAStatements.S_mo_484753
import Mathlib

-- Problem: mo-484753
-- Upstream: https://mathoverflow.net/questions/484753
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_484753 LinearMap Module

namespace OMA.Aux_mo_484753

lemma negdet (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :
    LinearMap.det (-LinearMap.id : X →ₗ[ℝ] X) = (-1) ^ finrank ℝ X := by
  simpa using LinearMap.det_smul (-1 : ℝ) (LinearMap.id : X →ₗ[ℝ] X)

lemma orthdet {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (f : E →ₗ[ℝ] (Fin n → ℝ)) (hf : Function.Injective f)
    (t : E →ₗ[ℝ] E) (ho : ∀ x y, f (t x) ⬝ᵥ f (t y) = f x ⬝ᵥ f y) :
    LinearMap.det t = (-1) ^ finrank ℝ (ker (t + .id)) := by
  let a := t + .id
  let R := range a
  have hR : R ≤ R.comap t := by
    rintro _ ⟨y, rfl⟩
    exact ⟨t y, show t (t y) + t y = t (t y + y) by rw [map_add]⟩
  let s := t.restrict (p := R) (q := R) (fun _ h => hR h)
  let B : LinearMap.BilinForm ℝ R :=(dotProductBilin ℝ ℝ).compl₁₂ (f ∘ₗ a ∘ₗ R.subtype) (f ∘ₗ R.subtype)
  have hn : B.Nondegenerate := by
    suffices ∀ x, B x x = 0 → x = 0 from ⟨fun x h => this x (h x), fun x h => this x (h x)⟩
    rintro ⟨_, y, rfl⟩ hx
    change f (a (a y)) ⬝ᵥ f (a y) = 0 at hx
    have h : a (a y) = 0 := by
      apply hf
      rw [map_zero, ← dotProduct_self_eq_zero]
      change f (t (a y) + a y) ⬝ᵥ f (t (a y) + a y) = 0
      change f (t (a y) + a y) ⬝ᵥ f (a y) = 0 at hx
      rw [map_add] at hx ⊢
      rw [add_dotProduct] at hx
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (f (a y)), ho]
      linarith
    have hk : t (a y) = -a y := eq_neg_of_add_eq_zero_left h
    apply Subtype.ext
    apply hf
    change f (a y) = f 0
    rw [map_zero, ← dotProduct_self_eq_zero]
    have h := ho y (a y)
    rw [hk, map_neg, dotProduct_neg] at h
    change f (t y + y) ⬝ᵥ _ = _
    rw [map_add, add_dotProduct]
    linarith
  have hs : LinearMap.det s = 1 := by
    let b := finBasis ℝ R
    have he : LinearMap.BilinForm.toMatrix b B * toMatrix b b s =
        (LinearMap.BilinForm.toMatrix b B).transpose := by
      rw [← LinearMap.BilinForm.toMatrix_compRight]
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.transpose_apply]
      change f (t (b i) + b i) ⬝ᵥ f (t (b j)) = f (t (b j) + b j) ⬝ᵥ f (b i)
      simp only [map_add, add_dotProduct, ho]
      rw [dotProduct_comm (f (b i)), dotProduct_comm (f (b i)), add_comm]
    apply mul_left_cancel₀ ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn)
    rw [← det_toMatrix b, ← Matrix.det_mul, he, Matrix.det_transpose, mul_one]
  have hq : R.mapQ R t hR = -.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact (Submodule.Quotient.eq R).2 ⟨x, by simp [a]⟩
  have hd : finrank ℝ (E ⧸ R) = finrank ℝ (ker a) := by
    have := R.finrank_quotient_add_finrank
    have : finrank ℝ R + _ = _ := a.finrank_range_add_finrank_ker
    omega
  rw [det_eq_det_mul_det R t hR, hq, negdet, hd, show LinearMap.det (t.restrict hR) = 1 from hs, one_mul]

variable {G : Type} [Group G] {n m : ℕ}

lemma fixedDet (V : OrthogonalRep G n) (T : EquivOrthAut V) (H : Subgroup G) :
    LinearMap.det (fixedRestriction V T H) =
      (-1) ^ finrank ℝ (negOneFixedSubspace V T H) := by
  let e : ker (fixedRestriction V T H + .id) ≃ₗ[ℝ] negOneFixedSubspace V T H :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq]
  exact orthdet _ (Submodule.subtype_injective _) _ (fun _ _ => T.isOrth _ _)

lemma sumSign (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G) :
    tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H := by
  let U := directSumRep V W
  let L := fun x : Fin (n+m) → ℝ => fun j => x (Fin.castAdd m j)
  let R := fun x : Fin (n+m) → ℝ => fun j => x (Fin.natAdd n j)
  have hl g x : L (U.ρ g x) = V.ρ g (L x) := by
    funext j
    simp [L, U, directSumRep]
  have hr g x : R (U.ρ g x) = W.ρ g (R x) := by
    funext j
    simp [R, U, directSumRep, Fin.natAdd]
  let e : fixedSubspace U H ≃ₗ[ℝ] (fixedSubspace V H × fixedSubspace W H) :=
    { toFun := fun x =>
        (⟨L x.1, fun g hg => by rw [← hl, x.2 g hg]⟩,
         ⟨R x.1, fun g hg => by rw [← hr, x.2 g hg]⟩)
      invFun := fun p => ⟨Fin.append p.1.1 p.2.1, fun g hg => by
        have h : L (Fin.append p.1.1 p.2.1) = p.1.1 := funext (Fin.append_left _ _)
        have k : R (Fin.append p.1.1 p.2.1) = p.2.1 := funext (Fin.append_right _ _)
        rw [← Fin.append_castAdd_natAdd (f := U.ρ g _)]
        change Fin.append (L _) (R _) = _
        rw [hl, hr, h, k, p.1.2 g hg, p.2.2 g hg]⟩
      left_inv := fun _ => Subtype.ext Fin.append_castAdd_natAdd
      right_inv := fun _ => Prod.ext (Subtype.ext (funext (Fin.append_left _ _)))
        (Subtype.ext (funext (Fin.append_right _ _)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold tomDieckSign
  rw [e.finrank_eq, finrank_prod, pow_add]

lemma squareSign (V : OrthogonalRep G n) (H : Subgroup G) :
    tomDieckSign (directSumRep V V) H = 1 := by
  rw [sumSign, tomDieckSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

lemma complexSign (V : OrthogonalRep G n) (h : HasEquivComplexStructure V) (H : Subgroup G) :
    tomDieckSign V H = 1 := by
  obtain ⟨J, hJ, hc⟩ := h
  let j := J.restrict (p := fixedSubspace V H) (q := fixedSubspace V H)
    (fun x hx g hg => by rw [← hc, hx g hg])
  have hj : j ∘ₗ j = -.id := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hJ x.1)
  have he := congrArg LinearMap.det hj
  rw [det_comp, negdet] at he
  have := mul_self_nonneg (LinearMap.det j)
  apply Even.neg_one_pow
  by_contra hn
  rw [(Nat.not_even_iff_odd.1 hn).neg_one_pow] at he
  linarith

def triv : OrthogonalRep C2 1 where
  ρ := 1
  isOrth _ _ _ := rfl

def sgn : OrthogonalRep C2 1 where
  ρ :=
    { toFun := fun g => match g with
        | .one => 1
        | .neg => -1
      map_one' := rfl
      map_mul' := by rintro ⟨⟩ ⟨⟩ <;> ext <;> simp <;> rfl }
  isOrth := by rintro ⟨⟩ x y <;> simp

lemma trivSign (H : Subgroup C2) : tomDieckSign triv H = -1 := by
  have he : fixedSubspace triv H = ⊤ := top_unique fun _ _ _ _ => rfl
  rw [tomDieckSign, he]
  simp

lemma sgnBot : tomDieckSign sgn ⊥ = -1 := by
  have he : fixedSubspace sgn ⊥ = ⊤ := top_unique fun x _ g hg => by
    simp [Subgroup.mem_bot.1 hg]
  rw [tomDieckSign, he]
  simp

lemma sgnTop : tomDieckSign sgn ⊤ = 1 := by
  have he : fixedSubspace sgn ⊤ = ⊥ := bot_unique fun x hx => by
    have h : -x = x := hx C2.neg trivial
    exact funext fun i => CharZero.neg_eq_self_iff.1 (congr_fun h i)
  rw [tomDieckSign, he]
  simp

lemma realize (u : Subgroup C2 → ℤ) (hu : ∀ H, u H = 1 ∨ u H = -1) :
    ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H, tomDieckSign V H = u H := by
  suffices ∃ (n : ℕ) (V : OrthogonalRep C2 n),
      tomDieckSign V ⊥ = u ⊥ ∧ tomDieckSign V ⊤ = u ⊤ by
    obtain ⟨n,V,hb,ht⟩ := this
    refine ⟨n,V,fun H => ?_⟩
    by_cases h : C2.neg ∈ H
    · obtain rfl : H = ⊤ := top_unique fun g _ => by
        cases g
        exacts [H.one_mem, h]
      exact ht
    · obtain rfl : H = ⊥ := bot_unique fun g hg => by
        cases g
        exacts [rfl, (h hg).elim]
      exact hb
  rcases hu ⊥ with hb | hb <;> rcases hu ⊤ with ht | ht <;> rw [hb, ht]
  · exact ⟨_, directSumRep triv triv, squareSign .., squareSign ..⟩
  · exact ⟨_, directSumRep triv sgn, by simp [sumSign, trivSign, sgnBot],
      by simp [sumSign, trivSign, sgnTop]⟩
  · exact ⟨_, sgn, sgnBot, sgnTop⟩
  · exact ⟨_, triv, trivSign _, trivSign _⟩

end OMA.Aux_mo_484753

open OMA.Aux_mo_484753

theorem OMA.solution : type_of% @OMA.S_mo_484753.main := by
  refine ⟨fun G _ n V T => ⟨fun g x hx => ?_, fixedDet V T⟩, fun G _ n V H => ?_,
    fun _ _ _ _ => sumSign, fun _ _ _ => squareSign, fun _ _ _ => complexSign, realize⟩
  · change T.toLinearMap x + x = 0 at hx
    change T.toLinearMap (V.ρ g x) + V.ρ g x = 0
    rw [T.comm, ← map_add, hx, map_zero]
  · rw [show fixedRestriction V (negIdAut V) H = -.id from rfl, negdet, tomDieckSign]
    norm_cast
