import OMAStatements.S_mo_275163

open OMA.S_mo_275163

namespace CohomHelpers

variable {C D : ℤ → Type*} [∀ p, AddCommGroup (C p)] [∀ p, AddCommGroup (D p)]
  (d : ∀ p : ℤ, C p →+ C (p + 1)) (δ : ∀ p : ℤ, D p →+ D (p + 1))
  (f : ∀ p : ℤ, C p →+ D p)
  (hf : ∀ (p : ℤ) (x : C p), δ p (f p x) = f (p + 1) (d p x))

def cycles (p : ℤ) : (d p).ker →+ (δ p).ker where
  toFun z := ⟨f p z.1, by
    show δ p (f p z.1) = 0
    rw [hf, z.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (f p))
  map_add' x y := Subtype.ext (map_add (f p) x.1 y.1)

def induced (p : ℤ) : Cohom d p →+ Cohom δ p :=
  QuotientAddGroup.map (coboundarySubgroup d p) (coboundarySubgroup δ p)
    (cycles d δ f hf (p + 1)) (by
      rintro z ⟨y, hy⟩
      refine ⟨f p y, ?_⟩
      change δ p (f p y) = f (p + 1) z.1
      rw [hf, hy])

lemma inverse (g : ∀ p : ℤ, D p →+ C p)
    (hg : ∀ (p : ℤ) (x : D p), d p (g p x) = g (p + 1) (δ p x))
    (A : ∀ p : ℤ, C (p + 1) →+ C p)
    (h : ∀ (p : ℤ) (x : C (p + 1)),
      x - g (p + 1) (f (p + 1) x) = d p (A p x) + A (p + 1) (d (p + 1) x))
    (p : ℤ) : Function.LeftInverse (induced δ d g hg p) (induced d δ f hf p) := by
  intro x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  symm
  change QuotientAddGroup.mk z =
    (QuotientAddGroup.mk (cycles δ d g hg (p + 1) (cycles d δ f hf (p + 1) z)) : Cohom d p)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨A p z.1, ?_⟩
  change d p (A p z.1) = z.1 - g (p + 1) (f (p + 1) z.1)
  rw [h, z.2, map_zero, add_zero]

end CohomHelpers

open CohomHelpers

theorem OMA.solution : type_of% @OMA.S_mo_275163.main := by
  intro Ω D _ _ dΩ dD i R AΩ AD hi hR hΩ hD p
  refine ⟨{ toFun := induced dΩ dD i hi p
            invFun := induced dD dΩ R hR p
            left_inv := inverse dΩ dD i hi R hR AΩ hΩ p
            right_inv := inverse dD dΩ R hR i hi AD hD p
            map_add' := map_add (induced dΩ dD i hi p) }, ?_⟩
  intro z
  rfl
