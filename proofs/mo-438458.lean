import OMAStatements.S_mo_438458
import Mathlib

-- Problem: mo-438458
-- Upstream: https://mathoverflow.net/questions/438458
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


namespace OMA.Aux_mo_438458
open OMA.S_mo_438458

lemma reduced (k : Type) [Field k] [NumberField k] : IsReduced (Adeles k) := by
  constructor
  intro x hx
  apply Prod.ext
  · funext v
    let e : Adeles k →+* v.Completion :=
      { toFun := fun a => a.1 v
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    exact (hx.map e).eq_zero
  · apply IsDedekindDomain.FiniteAdeleRing.ext k
    intro v
    let e : Adeles k →+* v.adicCompletion k :=
      { toFun := fun a => a.2 v
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    exact (hx.map e).eq_zero

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

lemma det_one [IsReduced R] [Module.Free R V] [Module.Finite R V]
    (T : Module.End R V) (h : IsNilpotent (T - 1)) : T.det = 1 := by
  nontriviality R
  have hn : IsNilpotent (1 - T) := by simpa using h.neg
  have he : IsNilpotent (LinearMap.charpoly (1 - T) - Polynomial.X ^ Module.finrank R V) := by
    rw [Module.finrank_eq_card_chooseBasisIndex]
    apply Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
    exact hn.map (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis R V))
  have hz := (he.map (Polynomial.evalRingHom (1 : R))).eq_zero
  simpa [Polynomial.coe_evalRingHom, LinearMap.eval_charpoly, sub_eq_zero] using hz

lemma block [IsReduced R] (a b : V ≃ₗ[R] V) (ha : Unipotent a) (hb : Unipotent b)
    (L : Submodule R (V × V)) [Module.Free R L] [Module.Finite R L]
    (g p : (V × V) ≃ₗ[R] (V × V)) (hp : ∀ v ∈ L, p v ∈ L)
    (eq : p = g * LinearEquiv.prodCongr a b * g⁻¹) : detOn L p hp = 1 := by
  subst p
  apply det_one
  let T := (g * LinearEquiv.prodCongr a b * g⁻¹).toLinearMap.restrict hp - 1
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨i+j, ?_⟩
  ext x : 1
  apply Subtype.ext
  apply g.symm.injective
  have aux (n : ℕ) : g.symm ((T ^ n) x : L) =
      (((a.toLinearMap - 1) ^ n) (g.symm x).1,
       ((b.toLinearMap - 1) ^ n) (g.symm x).2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ']
      change g.symm (g (LinearEquiv.prodCongr a b (g.symm ((T ^ n) x : L))) -
        ((T ^ n) x : L).val) = _
      rw [map_sub, LinearEquiv.symm_apply_apply, ih]
      rfl
  change g.symm ((T ^ (i+j)) x : L) = g.symm (0 : V × V)
  rw [aux, pow_add, pow_add, hi, hj]
  simp

end OMA.Aux_mo_438458

open OMA.S_mo_438458 OMA.Aux_mo_438458

theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk h₁ h₂ hStab
    modulus hModulus ω hω f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  let _ := reduced k
  have hm (a : N₁) (b : N₂) :
      modulus (detOn L (γ * embed (a.val, b.val) * γ⁻¹).val (hStab a b)) = 1 := by
    rw [block _ _ (h₁ a) (h₂ b) L γ.val _ (hStab a b) (by
      rw [← hEmbed]
      rfl), hModulus]
  refine ⟨hm, ?_⟩
  have hf (a : N₁) (b : N₂) (x : H) :
      f (γ * embed (a.val, b.val) * x) = f (γ * x) := by
    have e := hSection _ (γ * x) (hStab a b)
    rw [hm, hω, one_mul, ← mul_assoc, mul_assoc (γ * embed _) γ⁻¹ γ,
      inv_mul_cancel, mul_one] at e
    exact e
  refine ⟨hf, ?_⟩
  apply integral_congr_ae
  filter_upwards with m
  simp only [mul_assoc _ (embed m.out.val) (embed (g₁, g₂)), hf, integral_const_mul]
  rw [← integral_prod_mul]
