import OMAStatements.S_mo_289309

/-!
# Double dual of the simple module of a local ring: the universal description

MathOverflow 289309 asks two things about `S**` for the simple left module `S = A/J` of a local
Artin algebra: whether it can be indecomposable, and how it is described in general.

This file proves the general description (conjunct 2 of the catalogue statement) and reduces the
problem to the three remaining claims:

* `H1`: the concrete witness — a finite dimensional local `ℚ`-algebra, not self-injective on either
  side, whose simple module has an indecomposable double dual (the question's first part).
* `H2`: the summand-by-summand description, given a decomposition of the left socle into cyclic
  right ideals.
* `H3`: the semisimple-socle description, including decomposability for `t ≥ 2`.

The universal description is proved outright: evaluating a map `A/J →ₗ A` at `1` is an isomorphism
onto the right annihilator `r_A(J)` of the maximal ideal (an element killed by `J` extends to the
quotient, and `φ a = a • φ 1`), and the double dual of `S` is `Hom_{Aᵒᵖ}(r_A(J), A)` by
precomposing with that identification.

Every auxiliary object below is a local `let` inside the proof of a lemma; the file declares no
data of its own, only the three hypotheses and the lemmas that use them.
-/
namespace OMA.R_mo_289309_R1

open OMA.S_mo_289309

/-- Question 1: a non-self-injective local Artin `ℚ`-algebra whose simple module has an
indecomposable double dual. -/
def H1 : Prop :=
  ∃ A : LocalQAlgebra,
    Module.Finite ℚ A.carrier ∧
    IsArtinianRing A.carrier ∧
    IsArtinianRing A.carrierᵐᵒᵖ ∧
    ¬ Module.Injective A.carrier A.carrier ∧
    ¬ Module.Injective A.carrierᵐᵒᵖ A.carrierᵐᵒᵖ ∧
    IsSimpleModule A.carrier (SimpleLeftModule A.carrier) ∧
    IsIndecomposableModule A.carrier (DoubleDual A.carrier (SimpleLeftModule A.carrier))

/-- Question 2, summand by summand: a decomposition of the left socle into cyclic right ideals
describes the double dual as the sum of the corresponding double-annihilator left ideals. -/
def H2 : Prop :=
  ∀ (A : Type) [Ring A] [IsLocalRing A] (n : ℕ) (y : Fin n → A),
    Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
      ((i : Fin n) → cyclicRightIdeal A (y i))) →
    Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      ((i : Fin n) → doubleAnnihilatorIdeal A (y i)))

/-- Question 2 in the semisimple case: a socle of length `t` gives `t` copies of `l_A(J)`, and the
double dual is decomposable once `t ≥ 2` and `l_A(J)` is nontrivial. -/
def H3 : Prop :=
  ∀ (A : Type) [Ring A] [IsLocalRing A] (t : ℕ),
    Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
      (Fin t → (A ⧸ nonunitsRightIdeal A))) →
    Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A))) ∧
    (2 ≤ t → Nontrivial (leftAnnihilator A (nonunitsIdeal A : Set A)) →
      ¬ IsIndecomposableModule A (DoubleDual A (SimpleLeftModule A)))

/-- `S* = Hom_A(A/J, A)` is the right annihilator of the maximal ideal: evaluation at `1` is an
`Aᵐᵒᵖ`-linear equivalence, and every `x` killed by `J` extends to a map out of the quotient. -/
lemma exists_dual (A : Type) [Ring A] [IsLocalRing A] :
    ∃ e : ((SimpleLeftModule A) →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ]
        rightAnnihilator A (nonunitsIdeal A : Set A),
      ∀ φ : (SimpleLeftModule A) →ₗ[A] A, e φ = φ (Submodule.Quotient.mk (1 : A)) := by
  classical
  -- multiplication on the left by a fixed element, as an `Aᵐᵒᵖ`-linear map on `A`
  let mulR : A → A →ₗ[A] A := fun x =>
    { toFun := fun a => a * x
      map_add' := fun a b => add_mul a b x
      map_smul' := fun c a => by simp [mul_assoc] }
  -- an element killed by `J` gives a well defined map out of the quotient
  let mkD : (x : A) → (∀ j ∈ (nonunitsIdeal A : Set A), j * x = 0) →
      (SimpleLeftModule A) →ₗ[A] A := fun x hx =>
    Submodule.liftQ (nonunitsIdeal A) (mulR x) (fun j hj => hx j hj)
  have mkD_mk : ∀ (x : A) (hx : ∀ j ∈ (nonunitsIdeal A : Set A), j * x = 0) (a : A),
      mkD x hx (Submodule.Quotient.mk a) = a * x := fun x hx a =>
    Submodule.liftQ_apply (nonunitsIdeal A) (mulR x) a
  have mem_iff : ∀ x : A, x ∈ rightAnnihilator A (nonunitsIdeal A : Set A) ↔
      ∀ j ∈ (nonunitsIdeal A : Set A), j * x = 0 := fun x =>
    Iff.rfl
  have mk_eq_smul : ∀ a : A,
      (Submodule.Quotient.mk a : SimpleLeftModule A) = a • (Submodule.Quotient.mk (1 : A)) :=
    fun a => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      rw [smul_eq_mul, mul_one]
  refine ⟨{ toFun := fun φ =>
              ⟨φ (Submodule.Quotient.mk (1 : A)), by
                rw [mem_iff]
                intro j hj
                have h0 : (Submodule.Quotient.mk j : SimpleLeftModule A) = 0 :=
                  (Submodule.Quotient.mk_eq_zero _).2 hj
                calc j * φ (Submodule.Quotient.mk (1 : A))
                    = j • φ (Submodule.Quotient.mk (1 : A)) := rfl
                  _ = φ (j • (Submodule.Quotient.mk (1 : A))) := (map_smul φ j _).symm
                  _ = φ (Submodule.Quotient.mk j) := by rw [← mk_eq_smul j]
                  _ = 0 := by rw [h0, map_zero]⟩
            invFun := fun x => mkD x.1 ((mem_iff x.1).1 x.2)
            left_inv := fun φ => by
              apply LinearMap.ext
              intro x
              obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (nonunitsIdeal A) x
              show mkD (φ (Submodule.Quotient.mk (1 : A))) _ (Submodule.Quotient.mk a) =
                φ (Submodule.Quotient.mk a)
              rw [mkD_mk]
              conv_rhs => rw [mk_eq_smul a]
              rw [map_smul]
              simp
            right_inv := fun x => by
              apply Subtype.ext
              show mkD x.1 _ (Submodule.Quotient.mk (1 : A)) = x.1
              rw [mkD_mk]
              exact one_mul x.1
            map_add' := fun φ ψ => by
              apply Subtype.ext
              simp
            map_smul' := fun r φ => by
              apply Subtype.ext
              simp [LinearMap.smul_apply] }, fun φ => rfl⟩

/-- The double dual is `Hom` out of the right annihilator, transported along an identification of
`S*` with `r_A(J)`: precomposition preserves the `A`-action, which is taken on values. -/
lemma exists_dd (A : Type) [Ring A] [IsLocalRing A]
    (e : ((SimpleLeftModule A) →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ]
      rightAnnihilator A (nonunitsIdeal A : Set A)) :
    ∃ e' : DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A),
      ∀ f : DoubleDual A (SimpleLeftModule A), e' f = f.comp e.symm.toLinearMap := by
  refine ⟨{ toFun := fun f => f.comp e.symm.toLinearMap
            invFun := fun g => g.comp e.toLinearMap
            left_inv := fun f => by
              ext x
              simp
            right_inv := fun g => by
              ext x
              simp
            map_add' := fun f g => by
              ext x
              simp
            map_smul' := fun c f => by
              ext x
              simp [LinearMap.smul_apply] }, fun f => rfl⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_289309.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_, h2, h3⟩
  intro A _ _
  obtain ⟨e, -⟩ := exists_dual A
  obtain ⟨e', -⟩ := exists_dd A e
  exact ⟨⟨e⟩, ⟨e'⟩⟩

end OMA.R_mo_289309_R1
