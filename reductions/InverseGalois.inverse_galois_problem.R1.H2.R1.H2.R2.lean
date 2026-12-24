import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1
import Mathlib

/-!
# Abelian case, quotient closure, and integral models for the Inverse Galois core

Reduces `InverseGalois.inverse_galois_problem.R1.H2.R1.H2` (every subgroup `H ≤ S_n` with
`4 ≤ n`, `4 ≤ |H|` is the Galois group of a monic integer polynomial irreducible over `ℚ`)
to two quotient-closed statements about abstract finite groups.

Proved here:

* **Abelian case.** Every finite abelian group is realizable over `ℚ`: choose distinct primes
  `p_g ≡ 1 [MOD |G|]` (Dirichlet), so that `Gal(ℚ(ζ_m)/ℚ) ≃ (ℤ/m)ˣ ≃ ∏ (ℤ/p_g)ˣ` with
  `m = ∏ p_g`; each cyclic factor surjects onto `⟨g⟩`, and the fixed field of the kernel of the
  induced surjection realizes `G`.
* **Quotient closure.** If a realizable finite group surjects onto `G`, then `G` is realizable
  (fixed field of the kernel).
* **Integral models.** Every Galois realization of a finite group over `ℚ` comes from a monic
  integer polynomial that is irreducible over `ℚ`: the minimal polynomial over `ℤ` of an
  integral primitive element.

Remaining hypotheses (Shafarevich's theorem and the non-solvable core), weakened to "some
realizable finite group surjects onto `G`":

* `H1`: every non-abelian finite solvable group is a quotient of a realizable finite group.
* `H2`: every non-solvable finite group is a quotient of a realizable finite group.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2

open Polynomial IntermediateField

/-- Non-abelian finite solvable groups (Shafarevich's theorem, in quotient-closed form). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → (∃ x y : G, x * y ≠ y * x) →
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ), InverseGalois.IsRealizable ℚ Γ ∧
      ∃ f : Γ →* G, Function.Surjective f

/-- Non-solvable finite groups, in quotient-closed form. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ), InverseGalois.IsRealizable ℚ Γ ∧
      ∃ f : Γ →* G, Function.Surjective f

/-- If the Galois group of a finite Galois extension of `ℚ` surjects onto `G`, then `G` is
realizable over `ℚ`: take the fixed field of the kernel. -/
lemma realizable_of_surjective {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [IsGalois ℚ L] {G : Type} [Group G] (f : Gal(L/ℚ) →* G) (hf : Function.Surjective f) :
    InverseGalois.IsRealizable ℚ G :=
  ⟨⟨{ L := fixedField f.ker
      to_field := (fixedField f.ker).toField
      to_algebra := (fixedField f.ker).algebra'
      to_isGalois := IsGalois.of_fixedField_normal_subgroup f.ker
      iso := (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
        (IsGalois.normalAutEquivQuotient f.ker) }⟩⟩

/-- Quotients of realizable finite groups are realizable. -/
lemma realizable_of_quotient {Γ G : Type} [Group Γ] [Finite Γ] [Group G]
    (hΓ : InverseGalois.IsRealizable ℚ Γ) (f : Γ →* G) (hf : Function.Surjective f) :
    InverseGalois.IsRealizable ℚ G := by
  obtain ⟨⟨⟨L, hL, hAlg, hGal, e⟩⟩⟩ := hΓ
  let _ : Field L := hL
  let _ : Algebra ℚ L := hAlg
  have _ : IsGalois ℚ L := hGal
  have _ : Finite (L ≃ₐ[ℚ] L) := Finite.of_equiv Γ e.toEquiv
  have _ : FiniteDimensional ℚ L := IsGalois.finiteDimensional_of_finite ℚ L
  refine realizable_of_surjective (f.comp e.symm.toMonoidHom) ?_
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact hf.comp e.symm.surjective

/-- A cyclic group surjects onto any cyclic group whose order divides its order. -/
lemma exists_surjective_of_dvd {H G : Type*} [Group H] [Group G] (hH : IsCyclic H)
    (hG : IsCyclic G) (h : Nat.card G ∣ Nat.card H) :
    ∃ f : H →* G, Function.Surjective f := by
  let eH := zmodCyclicMulEquiv hH
  let eG := zmodCyclicMulEquiv hG
  let c : Multiplicative (ZMod (Nat.card H)) →* Multiplicative (ZMod (Nat.card G)) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod (Nat.card G))).toAddMonoidHom
  have hc : Function.Surjective c := ZMod.castHom_surjective h
  refine ⟨eG.toMonoidHom.comp (c.comp eH.symm.toMonoidHom), ?_⟩
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact eG.surjective.comp (hc.comp eH.symm.surjective)

/-- Distinct primes `≡ 1 [MOD k]`, indexed by any finite type. -/
lemma exists_primes (ι : Type*) [Finite ι] {k : ℕ} (hk : k ≠ 0) :
    ∃ p : ι → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ p i ≡ 1 [MOD k] := by
  have : Infinite {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD k]} :=
    (Nat.infinite_setOfPred_prime_modEq_one hk).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let emb := Infinite.natEmbedding {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD k]}
  refine ⟨fun i => (emb (e i : ℕ)).1, ?_, fun i => (emb (e i : ℕ)).2⟩
  intro i j hij
  apply e.injective
  apply Fin.val_injective
  apply emb.injective
  exact Subtype.ext hij

/-- Every finite group whose elements commute is realizable over `ℚ` (inside a cyclotomic
field). -/
lemma realizable_of_comm (G : Type) [Group G] [Finite G] (hG : ∀ x y : G, x * y = y * x) :
    InverseGalois.IsRealizable ℚ G := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  obtain ⟨p, hpinj, hp⟩ := exists_primes G (Nat.card_pos (α := G)).ne'
  have hcop : Pairwise (Function.onFun Nat.Coprime p) := fun i j hij =>
    (Nat.coprime_primes (hp i).1 (hp j).1).2 (hpinj.ne hij)
  have hm0 : 0 < ∏ g, p g := Finset.prod_pos fun g _ => (hp g).1.pos
  have _ : NeZero (∏ g, p g) := ⟨hm0.ne'⟩
  have _ : NeZero ((∏ g, p g : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 hm0.ne'⟩
  have _ : IsCyclotomicExtension {∏ g, p g} ℚ (CyclotomicField (∏ g, p g) ℚ) :=
    CyclotomicField.isCyclotomicExtension (∏ g, p g) ℚ
  have _ : IsGalois ℚ (CyclotomicField (∏ g, p g) ℚ) :=
    IsCyclotomicExtension.isGalois {∏ g, p g} ℚ (CyclotomicField (∏ g, p g) ℚ)
  let e1 : Gal(CyclotomicField (∏ g, p g) ℚ/ℚ) ≃* (ZMod (∏ g, p g))ˣ :=
    IsCyclotomicExtension.autEquivPow (CyclotomicField (∏ g, p g) ℚ)
      (cyclotomic.irreducible_rat hm0)
  let e2 : (ZMod (∏ g, p g))ˣ ≃* (Π g, ZMod (p g))ˣ :=
    Units.mapEquiv (ZMod.prodEquivPi p hcop).toMulEquiv
  let e3 : (Π g, ZMod (p g))ˣ ≃* Π g, (ZMod (p g))ˣ := MulEquiv.piUnits
  have hs : ∀ g : G, ∃ s : (ZMod (p g))ˣ →* Subgroup.zpowers g, Function.Surjective s := by
    intro g
    have _ : Fact (p g).Prime := ⟨(hp g).1⟩
    refine exists_surjective_of_dvd inferInstance inferInstance ?_
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card (α := (ZMod (p g))ˣ), ZMod.card_units]
    exact (orderOf_dvd_natCard g).trans ((Nat.modEq_iff_dvd' (hp g).1.one_le).1 (hp g).2.symm)
  choose s hs using hs
  let φ : ∀ g : G, (ZMod (p g))ˣ →* G := fun g => (Subgroup.zpowers g).subtype.comp (s g)
  have hcomm : Pairwise fun i j => ∀ (x : (ZMod (p i))ˣ) (y : (ZMod (p j))ˣ),
      Commute (φ i x) (φ j y) := fun _ _ _ _ _ => hG _ _
  let F : (Π g, (ZMod (p g))ˣ) →* G := MonoidHom.noncommPiCoprod φ hcomm
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨a, ha⟩ := hs y ⟨y, Subgroup.mem_zpowers y⟩
    refine ⟨Pi.mulSingle y a, ?_⟩
    simpa [F, φ] using congrArg Subtype.val ha
  refine realizable_of_surjective (F.comp (e3.toMonoidHom.comp (e2.toMonoidHom.comp
    e1.toMonoidHom))) ?_
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact hF.comp (e3.surjective.comp (e2.surjective.comp e1.surjective))

/-- A Galois realization of a finite group over `ℚ` is cut out by a monic integer polynomial
that is irreducible over `ℚ`. -/
lemma exists_monic_int_of_realizable (G : Type) [Group G] [Finite G]
    (h : InverseGalois.IsRealizable ℚ G) :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (G ≃* (f.map (Int.castRingHom ℚ)).Gal) := by
  obtain ⟨⟨⟨L, hL, hAlg, hGal, e⟩⟩⟩ := h
  let _ : Field L := hL
  let _ : Algebra ℚ L := hAlg
  have _ : IsGalois ℚ L := hGal
  have _ : Finite (L ≃ₐ[ℚ] L) := Finite.of_equiv G e.toEquiv
  have _ : FiniteDimensional ℚ L := IsGalois.finiteDimensional_of_finite ℚ L
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨d, hd⟩ := (IsGalois.integral ℚ a).exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) a
  set b : L := d • a with hbdef
  have hdL : algebraMap ℚ L ((d : ℤ) : ℚ) ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hb_eq : b = algebraMap ℚ L ((d : ℤ) : ℚ) * a := by
    simp [b, Submonoid.smul_def, zsmul_eq_mul]
  have hb : ℚ⟮b⟯ = ⊤ := by
    apply top_unique
    rw [← ha, adjoin_simple_le_iff]
    have hinv := (ℚ⟮b⟯).inv_mem ((ℚ⟮b⟯).algebraMap_mem ((d : ℤ) : ℚ))
    have hmul := (ℚ⟮b⟯).mul_mem hinv (mem_adjoin_simple_self ℚ b)
    have hab : (algebraMap ℚ L ((d : ℤ) : ℚ))⁻¹ * b = a := by
      rw [hb_eq, ← mul_assoc, inv_mul_cancel₀ hdL, one_mul]
    rwa [hab] at hmul
  have hint : IsIntegral ℚ b := IsGalois.integral ℚ b
  have hsplit : (minpoly ℚ b).IsSplittingField ℚ L := by
    refine ⟨IsGalois.splits ℚ b, ?_⟩
    rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hb,
      adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hint, minpoly.aeval _ _⟩
  have heq : (minpoly ℤ b).map (Int.castRingHom ℚ) = minpoly ℚ b :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hd).symm
  refine ⟨minpoly ℤ b, minpoly.monic hd, ?_⟩
  rw [heq]
  exact ⟨minpoly.irreducible hint,
    ⟨e.trans (Polynomial.IsSplittingField.algEquiv L (minpoly ℚ b)).autCongr⟩⟩

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1.H2 := by
  intro h1 h2 n H _ _
  have hR : InverseGalois.IsRealizable ℚ H := by
    by_cases hcomm : ∀ x y : H, x * y = y * x
    · exact realizable_of_comm H hcomm
    · push Not at hcomm
      by_cases hsol : Group.IsSolvable H
      · obtain ⟨Γ, _, _, hΓ, f, hf⟩ := h1 H hsol hcomm
        exact realizable_of_quotient hΓ f hf
      · obtain ⟨Γ, _, _, hΓ, f, hf⟩ := h2 H hsol
        exact realizable_of_quotient hΓ f hf
  exact exists_monic_int_of_realizable H hR

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2
