import OMAStatements.S_mo_275163
import Mathlib

-- Problem: mo-275163
-- Upstream: https://mathoverflow.net/questions/275163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_275163

open OMA.S_mo_275163

variable {C D : ℤ → Type*} [∀ p, AddCommGroup (C p)] [∀ p, AddCommGroup (D p)]
  (d : ∀ p : ℤ, C p →+ C (p + 1)) (δ : ∀ p : ℤ, D p →+ D (p + 1))
  (f : ∀ p : ℤ, C p →+ D p)
  (hf : ∀ p x, δ p (f p x) = f (p + 1) (d p x))

def induced (p : ℤ) : Cohom d p →+ Cohom δ p := by
  let F : (d (p + 1)).ker →+ (δ (p + 1)).ker :=
    { toFun := fun z => ⟨f (p + 1) z.val, by
        show δ (p + 1) (f (p + 1) z.val) = 0
        rw [hf, z.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (f (p + 1)))
      map_add' := fun x y => Subtype.ext (map_add (f (p + 1)) x.val y.val) }
  refine QuotientAddGroup.map _ _ F ?_
  rintro z ⟨y, hy⟩
  exact ⟨f p y, (hf p y).trans (congrArg (f (p + 1)) hy)⟩

theorem inverse (g : ∀ p : ℤ, D p →+ C p)
    (hg : ∀ p x, d p (g p x) = g (p + 1) (δ p x))
    (A : ∀ p : ℤ, C (p + 1) →+ C p)
    (h : ∀ p x, x - g (p + 1) (f (p + 1) x) =
      d p (A p x) + A (p + 1) (d (p + 1) x)) (p : ℤ) :
    Function.LeftInverse (induced δ d g hg p) (induced d δ f hf p) := by
  intro x
  refine QuotientAddGroup.induction_on x fun z => ?_
  symm
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨A p z.val, ?_⟩
  change d p (A p z.val) = z.val - g (p + 1) (f (p + 1) z.val)
  rw [h, z.property, map_zero, add_zero]

end OMA.Aux_mo_275163

open OMA.Aux_mo_275163

theorem OMA.solution : type_of% @OMA.S_mo_275163.main := by
  intro Ω D _ _ dΩ dD i R AΩ AD hi hR hΩ hD p
  refine ⟨{ toFun := induced dΩ dD i hi p
            invFun := induced dD dΩ R hR p
            left_inv := inverse dΩ dD i hi R hR AΩ hΩ p
            right_inv := inverse dD dΩ R hR i hi AD hD p
            map_add' := map_add _ }, fun _ => rfl⟩
