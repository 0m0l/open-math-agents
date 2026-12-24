import OMAStatements.S_mo_155491
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Module

open OMA.S_mo_155491

namespace Reynolds

variable {k G X Y M : Type} [Field k] [Group G] [Fintype G]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

lemma liftFixed (hc : (Fintype.card G : k) ≠ 0)
    (p : X →ₗ[k] M) (f : X →ₗ[k] Y) (t : G → X) (y : Y)
    (ht : ∀ g h : G, g • p (t h) = p (t (g * h)))
    (hf : ∀ g, f (t g) = y) :
    ∃ x : X, (∀ g : G, g • p x = p x) ∧ f x = y := by
  refine ⟨(Fintype.card G : k)⁻¹ • ∑ h, t h, ?_, ?_⟩
  · intro g
    rw [map_smul, map_sum, smul_comm g, Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (ht g)
  · rw [map_smul, map_sum]
    simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ hc]

end Reynolds

theorem OMA.solution : type_of% @OMA.S_mo_155491.main := by
  intro k G _ _ _ hc C _ _ _ _ d _ hd
  constructor
  · refine ⟨{
      toFun := fun x => ⟨⟨x.val.val, LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, LinearMap.mem_ker.mpr
        (Subtype.ext (LinearMap.mem_ker.mp x.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  intro n
  let D := dInv C d hd
  let Z := LinearMap.ker (d (n + 1))
  let W := LinearMap.ker (D (n + 1))
  let B := (LinearMap.range (d n)).comap Z.subtype
  let A := (LinearMap.range (D n)).comap W.subtype
  let I := cohomInvSub C d hd n
  let j : W →ₗ[k] Z :=
    { toFun := fun x => ⟨x.val.val, LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F : W →ₗ[k] I := (B.mkQ.comp j).codRestrict I (by
    intro x g
    change B.mkQ (⟨g • x.val.val, _⟩ : Z) = B.mkQ (j x)
    exact congrArg B.mkQ (Subtype.ext (x.val.property g)))
  have hker : A = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    change (∃ y : invSub k G (C n), D n y = x.val) ↔ B.mkQ (j x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y.val, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      change d n y = x.val.val at hy
      obtain ⟨z, hz, he⟩ := Reynolds.liftFixed hc (LinearMap.id : C n →ₗ[k] C n)
        (d n) (fun g : G => g • y) x.val.val
        (fun g h => (mul_smul g h y).symm)
        (fun g => by rw [hd, hy, x.val.property g])
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have hsurj : Function.Surjective F := by
    intro q
    obtain ⟨x, hx⟩ := B.mkQ_surjective q.val
    let t : G → Z := fun g => ⟨g • x.val, by
      rw [LinearMap.mem_ker, hd, LinearMap.mem_ker.mp x.property, smul_zero]⟩
    have ht (g : G) : B.mkQ (t g) = q.val := by
      change cohomAction C d hd n g (B.mkQ x) = q.val
      rw [hx]
      exact q.property g
    obtain ⟨z, hz, he⟩ := Reynolds.liftFixed hc Z.subtype B.mkQ t q.val
      (fun g h => (mul_smul g h x.val).symm) ht
    let w : W := ⟨⟨z.val, hz⟩, LinearMap.mem_ker.mpr
      (Subtype.ext (LinearMap.mem_ker.mp z.property))⟩
    exact ⟨w, Subtype.ext he⟩
  exact ⟨(Submodule.quotEquivOfEq A _ hker).trans (F.quotKerEquivOfSurjective hsurj)⟩
