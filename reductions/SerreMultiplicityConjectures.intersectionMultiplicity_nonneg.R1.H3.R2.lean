import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1

-- Reduction SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R2 of step SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3
-- Credit: @i-qedaudit

/-!
The parent asks for Serre's dimension bound and for vanishing of the intersection
multiplicity below the complementary dimension. Three supporting statements have
independent Lean proofs: the closed-point formula, common-parameter cancellation
and the dimension bound. The remaining vanishing case consists of incomparable
positive-dimensional primes meeting at the closed point, in ambient dimension
at least three, whose intersection contains no linear parameter.

The dimension input is the merged Serre factorization and its PRs 17119, 12944,
and 8736. The closed-point formula follows from the finite-length rank formula
using the additivity development in PR 36118. The common-parameter
case uses regular hypersurface cancellation from PR 8736. Desk note 944462 on
this step had already identified the common-parameter obstruction.
-/

namespace ClosedPointDimension
open IsLocalRing
open scoped TensorProduct

theorem tensor_quotients {R : Type*} [CommRing R] (I J : Ideal R) :
    Nonempty (((R ⧸ I) ⊗[R] (R ⧸ J)) ≃ₗ[R] R ⧸ I⊔J) := by
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (R ⧸ I) J).symm.restrictScalars R
  exact ⟨(e.trans (DoubleQuot.quotQuotEquivQuotSupₐ R I J)).toLinearEquiv⟩

theorem tensor_length {R : Type*} [CommRing R] (I J : Ideal R) :
    Module.length R ((R ⧸ I) ⊗[R] (R ⧸ J))=Module.length R (R ⧸ I⊔J) := by
  obtain ⟨e⟩ := tensor_quotients I J
  exact e.length_eq

theorem radical_iff_finite_tensor {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I J : Ideal R) (hi : I ≠ ⊤) (hj : J ≠ ⊤) :
    (I⊔J).radical=maximalIdeal R ↔ IsFiniteLength R ((R ⧸ I) ⊗[R] (R ⧸ J)) := by
  let A := I⊔J
  have le : A ≤ maximalIdeal R := sup_le (le_maximalIdeal hi) (le_maximalIdeal hj)
  have atp : A≠⊤ := fun e => (maximalIdeal.isMaximal R).ne_top (top_unique (e ▸ le))
  let _ : Nontrivial (R ⧸ A) := Ideal.Quotient.nontrivial_iff.mpr atp
  let _ : IsLocalRing (R ⧸ A) := IsLocalRing.of_surjective' (Ideal.Quotient.mk A) Ideal.Quotient.mk_surjective
  obtain ⟨e⟩ := tensor_quotients I J
  change (A.radical=maximalIdeal R) ↔ _
  constructor
  · intro rad
    have nrad : nilradical (R ⧸ A) = maximalIdeal (R ⧸ A) := by
      have h := Ideal.map_radical_of_surjective (f:=Ideal.Quotient.mk A) Ideal.Quotient.mk_surjective
        (I:=A) (by rw [Ideal.mk_ker])
      rw [rad,IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h
      change (⊥ : Ideal (R ⧸ A)).radical=_
      simpa only [Ideal.map_quotient_self] using h.symm
    let _ : (nilradical (R ⧸ A)).IsMaximal := nrad ▸ inferInstance
    let _ : IsArtinianRing (R ⧸ A) := isArtinianRing_iff_krullDimLE_zero.mpr
      (Ring.KrullDimLE.of_isMaximal_nilradical _)
    let _ : IsArtinian R (R ⧸ A) := isArtinian_of_surjective_algebraMap (R:=R ⧸ A)
      (S:=R) Ideal.Quotient.mk_surjective
    exact e.symm.isFiniteLength (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩)
  · intro finite
    let _ : IsArtinian R (R ⧸ A) := (isFiniteLength_iff_isNoetherian_isArtinian.mp (e.isFiniteLength finite)).2
    let _ : IsArtinianRing (R ⧸ A) := isArtinian_of_tower R inferInstance
    obtain ⟨n,h⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient A
    apply le_antisymm
    · exact (Ideal.radical_mono le).trans_eq (Ideal.IsPrime.radical (maximalIdeal.isMaximal R).isPrime)
    · intro x hx
      exact ⟨n,h (Ideal.pow_mem_pow hx n)⟩

end ClosedPointDimension

namespace ClosedPointDimension
open IsLocalRing

/-- Quotients by proper ideals of a Noetherian local ring have finite, nonnegative dimension.
This finite-dimension lemma also appears in the merged Serre dimension reduction. -/
lemma quotient_dimension_nat {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (I : Ideal S) (proper : I≠⊤) : ∃ n : ℕ, ringKrullDim (S ⧸ I)=(n:WithBot ℕ∞) := by
  have bound := (ringKrullDim_quotient_le I).trans (ringKrullDim_le_spanFinrank_maximalIdeal S)
  let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr proper
  have nonneg := ringKrullDim_nonneg_of_nontrivial (R:=S ⧸ I)
  cases h : ringKrullDim (S ⧸ I) with
  | bot => simp [h] at nonneg
  | coe e =>
    cases e with
    | top =>
      rw [h] at bound
      exact (ENat.natCast_ne_top _ (top_le_iff.mp (WithBot.coe_le_coe.mp bound))).elim
    | coe n => exact ⟨n,rfl⟩

lemma quotient_dimension_pos_of_not_le {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime] (nle : ¬ Q≤P) :
    (1:WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
  obtain ⟨p,ep⟩ := quotient_dimension_nat P ‹P.IsPrime›.ne_top
  have nz : p≠0 := by
    intro z
    have dim : ringKrullDim (S ⧸ P)=0 := by simpa [z] using ep
    let _ : Ring.KrullDimLE 0 (S ⧸ P) := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr dim
    have maxP : P.IsMaximal := Ideal.Quotient.maximal_of_isField P Ring.KrullDimLE.isField_of_isDomain
    exact nle ((eq_maximalIdeal maxP).symm ▸ le_maximalIdeal ‹Q.IsPrime›.ne_top)
  rw [ep]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz

lemma containing_maximal {S : Type*} [CommRing S] [IsLocalRing S] (P Q : Ideal S) [Q.IsPrime]
    (pq : P≤Q) (closed : (P⊔Q).radical=maximalIdeal S) : Q=maximalIdeal S := by
  simpa only [sup_eq_right.mpr pq,Ideal.IsPrime.radical ‹Q.IsPrime›] using closed

lemma boundary_pair {S : Type} [CommRing S] [IsRegularLocalRing S] (P Q : Ideal S)
    [P.IsPrime] [Q.IsPrime] (pq : P≤Q) (closed : (P⊔Q).radical=maximalIdeal S)
    (residue : P≠⊥ →
      Module.intersectionMultiplicity S (S ⧸ maximalIdeal S) (S ⧸ P)=0 ∧
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ maximalIdeal S)=0) :
    ringKrullDim (S ⧸ P)+ringKrullDim (S ⧸ Q)≤ringKrullDim S ∧
    (ringKrullDim (S ⧸ P)+ringKrullDim (S ⧸ Q)<ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)=0 ∧
      Module.intersectionMultiplicity S (S ⧸ Q) (S ⧸ P)=0) := by
  have qm := containing_maximal P Q pq closed
  subst Q
  have dm : ringKrullDim (S ⧸ maximalIdeal S)=0 := by
    change ringKrullDim (ResidueField S)=0
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  rw [dm,add_zero]
  refine ⟨ringKrullDim_quotient_le P,?_⟩
  intro gap
  have nz : P≠⊥ := by
    intro h
    rw [h,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)] at gap
    exact lt_irrefl _ gap
  exact (residue nz).symm

lemma ambient_at_least_three {S : Type*} [CommRing S] [IsRegularLocalRing S] (P Q : Ideal S)
    [P.IsPrime] [Q.IsPrime] (pq : ¬P≤Q) (qp : ¬Q≤P)
    (gap : ringKrullDim (S ⧸ P)+ringKrullDim (S ⧸ Q)<ringKrullDim S) : 3≤ringKrullDim S := by
  have p := quotient_dimension_pos_of_not_le P Q qp
  have q := quotient_dimension_pos_of_not_le Q P pq
  have two : (2:WithBot ℕ∞)<ringKrullDim S := (show (2:WithBot ℕ∞)≤_ by simpa only [show (1:WithBot ℕ∞)+1=2 by rfl] using add_le_add p q).trans_lt gap
  have dim := (IsRegularLocalRing.spanFinrank_maximalIdeal (R:=S)).symm
  rw [dim] at two ⊢
  have lt : 2<(maximalIdeal S).spanFinrank := by exact_mod_cast two
  exact_mod_cast (show 3≤(maximalIdeal S).spanFinrank by omega)

end ClosedPointDimension

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2
open IsLocalRing ClosedPointDimension

/-- A nonzero prime quotient has zero pairing, in both orders, with the residue field. -/
def H1 : Prop := ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
  ∀ (P : Ideal S) [P.IsPrime], P≠⊥ →
    Module.intersectionMultiplicity S (S ⧸ maximalIdeal S) (S ⧸ P)=0 ∧
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ maximalIdeal S)=0

/-- Cancellation when both primes contain a common member of a regular system of parameters. -/
def H2 : Prop := ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
  ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], (P⊔Q).radical=maximalIdeal S →
    ∀ g∈P⊓Q, g∉maximalIdeal S^2 → Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)=0

/-- The dimension inequality for incomparable primes meeting at the closed point. -/
def H3 : Prop := ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
  ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], ¬ P≤Q → ¬ Q≤P → (P⊔Q).radical=maximalIdeal S →
    ringKrullDim (S ⧸ P)+ringKrullDim (S ⧸ Q)≤ringKrullDim S

/-- Strict-dimension vanishing after removing the closed-point and common-parameter cases. -/
def H4 : Prop := ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
  ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], ¬ P≤Q → ¬ Q≤P → (P⊔Q).radical=maximalIdeal S →
    P⊓Q ≤ maximalIdeal S^2 → 3≤ringKrullDim S →
    ringKrullDim (S ⧸ P)+ringKrullDim (S ⧸ Q)<ringKrullDim S →
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)=0

theorem main : H1 → H2 → H3 → H4 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H3 := by
  intro atResidue common dimensions strict S _ _ _ P Q _ _ fin
  have closed := (radical_iff_finite_tensor P Q ‹P.IsPrime›.ne_top ‹Q.IsPrime›.ne_top).mpr fin
  by_cases pq : P≤Q
  · obtain ⟨dim,van⟩ := boundary_pair P Q pq closed (atResidue S P)
    exact ⟨dim,fun gap => (van gap).1⟩
  by_cases qp : Q≤P
  · have swapped : (Q⊔P).radical=maximalIdeal S := by rwa [sup_comm]
    obtain ⟨dim,van⟩ := boundary_pair Q P qp swapped (atResidue S Q)
    rw [add_comm] at dim van
    exact ⟨dim,fun gap => (van gap).2⟩
  refine ⟨dimensions S P Q pq qp closed,?_⟩
  intro gap
  by_cases tangent : P⊓Q ≤ maximalIdeal S^2
  · exact strict S P Q pq qp closed tangent (ambient_at_least_three P Q pq qp gap) gap
  · obtain ⟨g,hg,direction⟩ := SetLike.not_le_iff_exists.mp tangent
    exact common S P Q closed g hg direction

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2
