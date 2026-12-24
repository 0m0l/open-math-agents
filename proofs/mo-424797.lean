import OMAStatements.S_mo_424797
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace GroupIdealCode

open OMA.S_mo_424797

variable {G : Type} [Group G] [Finite G]

private lemma subgroupSum_coeff (H : Subgroup G) (g : G) [Decidable (g ∈ H)] :
    (subgroupSum H).coeff g = if g ∈ H then 1 else 0 := by
  classical
  unfold subgroupSum
  split <;> simp_all

private lemma generator_invariant (H : Subgroup G) (h : G) (hh : h ∈ H) :
    subgroupSum H * MonoidAlgebra.single h 1 = subgroupSum H := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one, subgroupSum_coeff,
    H.mul_mem_cancel_right (H.inv_mem hh)]

private lemma coset_coeff (H : Subgroup G) {w : BinaryAlgebra G} (hw : w ∈ groupCode H)
    {g h : G} (heq : (g : G ⧸ H) = h) : w.coeff g = w.coeff h := by
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  have hg : g⁻¹ * h ∈ H := QuotientGroup.eq.mp heq
  have hi : (x * subgroupSum H) * MonoidAlgebra.single (g⁻¹ * h) 1 = x * subgroupSum H := by
    rw [mul_assoc, generator_invariant H (g⁻¹ * h) hg]
  have hc := congrArg (fun z : BinaryAlgebra G ↦ z.coeff h) hi
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one] at hc
  simpa [mul_inv_rev, mul_assoc] using hc

private noncomputable def repeated (H : Subgroup G) (a : G ⧸ H → ZMod 2) :
    BinaryAlgebra G :=
  MonoidAlgebra.coeffEquiv.symm (Finsupp.equivFunOnFinite.symm (fun g : G ↦ a (g : G ⧸ H)))

private lemma repeated_coeff (H : Subgroup G) (a : G ⧸ H → ZMod 2) (g : G) :
    (repeated H a).coeff g = a (g : G ⧸ H) := rfl

omit [Finite G] in
private lemma mk_out (H : Subgroup G) (q : G ⧸ H) : ((q.out : G) : G ⧸ H) = q :=
  Quotient.out_eq q

private lemma single_times_generator (H : Subgroup G) (x g : G) (z : ZMod 2)
    [Decidable ((x : G ⧸ H) = g)] :
    (MonoidAlgebra.single x z * subgroupSum H).coeff g = if (x : G ⧸ H) = g then z else 0 := by
  classical
  rw [MonoidAlgebra.coeff_single_mul_apply, subgroupSum_coeff]
  by_cases h : (x : G ⧸ H) = g
  · simp [h, QuotientGroup.eq.mp h]
  · simp [h, mt QuotientGroup.eq.mpr h]

private lemma repeated_mem (H : Subgroup G) (a : G ⧸ H → ZMod 2) :
    repeated H a ∈ groupCode H := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨∑ q : G ⧸ H, MonoidAlgebra.single q.out (a q), ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext g
  simp only [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    single_times_generator, mk_out, repeated_coeff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private noncomputable def cosetEquiv (H : Subgroup G) :
    (G ⧸ H → ZMod 2) ≃ groupCode H where
  toFun a := ⟨repeated H a, repeated_mem H a⟩
  invFun w q := (w : BinaryAlgebra G).coeff q.out
  left_inv a := by
    funext q
    change (repeated H a).coeff q.out = a q
    rw [repeated_coeff, mk_out]
  right_inv w := by
    apply Subtype.ext
    apply MonoidAlgebra.coeff_injective
    ext g
    change (w : BinaryAlgebra G).coeff (g : G ⧸ H).out = (w : BinaryAlgebra G).coeff g
    exact coset_coeff H w.2 (mk_out H (g : G ⧸ H))

private lemma equivalence_coeff (H : Subgroup G) (a : G ⧸ H → ZMod 2) (g : G) :
    ((cosetEquiv H a : groupCode H) : BinaryAlgebra G).coeff g = a (g : G ⧸ H) :=
  repeated_coeff H a g

omit [Finite G] in
private lemma quotient_proj (H : Subgroup G) (g : G) :
    (Subgroup.groupEquivQuotientProdSubgroup (s := H) g).1 = (g : G ⧸ H) := rfl

private noncomputable def supportEquiv (H : Subgroup G) (a : G ⧸ H → ZMod 2) :
    ↥(repeated H a).coeff.support ≃ ({q : G ⧸ H // a q ≠ 0} × H) := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := H)
  refine
    { toFun := fun g ↦ (⟨(e g.1).1, ?_⟩, (e g.1).2)
      invFun := fun q ↦ ⟨e.symm (q.1.1, q.2), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [quotient_proj]
    simpa only [Finsupp.mem_support_iff, repeated_coeff] using g.2
  · rw [Finsupp.mem_support_iff, repeated_coeff, ← quotient_proj H, e.apply_symm_apply]
    exact q.1.2
  · intro g
    apply Subtype.ext
    exact e.symm_apply_apply g.1
  · intro q
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (e.apply_symm_apply (q.1.1, q.2))
    · change (e (e.symm (q.1.1, q.2))).2 = q.2
      exact congrArg Prod.snd (e.apply_symm_apply (q.1.1, q.2))

private lemma equivalence_weight (H : Subgroup G) (a : G ⧸ H → ZMod 2) :
    hammingWeight (cosetEquiv H a : BinaryAlgebra G) =
      Nat.card H * Nat.card {q : G ⧸ H // a q ≠ 0} := by
  change (repeated H a).coeff.support.card = _
  rw [← Nat.card_eq_finsetCard, Nat.card_congr (supportEquiv H a), Nat.card_prod, Nat.mul_comm]

private lemma code_card (H : Subgroup G) : Nat.card (groupCode H) = 2 ^ H.index := by
  rw [← Nat.card_congr (cosetEquiv H), Nat.card_fun, Nat.card_zmod, Subgroup.index]

private lemma weight_lower (H : Subgroup G) (w : BinaryAlgebra G) (hw : w ∈ groupCode H)
    (hn : w ≠ 0) : Nat.card H ≤ hammingWeight w := by
  let a := (cosetEquiv H).symm ⟨w, hw⟩
  have hrep : (cosetEquiv H a : BinaryAlgebra G) = w :=
    congrArg Subtype.val ((cosetEquiv H).apply_symm_apply ⟨w, hw⟩)
  have hnon : w.coeff ≠ 0 := by
    intro hc
    exact hn (MonoidAlgebra.coeff_injective (by simpa using hc))
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hnon
  let : Nonempty {q : G ⧸ H // a q ≠ 0} := ⟨⟨(g : G ⧸ H), by
    rw [← equivalence_coeff H a g, hrep]
    exact Finsupp.mem_support_iff.mp hg⟩⟩
  rw [← hrep, equivalence_weight]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Nat.card H)
    (Nat.card_pos (α := {q : G ⧸ H // a q ≠ 0}))

private lemma weight_attains (H : Subgroup G) :
    ∃ w ∈ groupCode H, w ≠ 0 ∧ hammingWeight w = Nat.card H := by
  classical
  let q₀ : G ⧸ H := (1 : G)
  let a : G ⧸ H → ZMod 2 := fun q ↦ if q = q₀ then 1 else 0
  refine ⟨(cosetEquiv H a : BinaryAlgebra G), (cosetEquiv H a).2, ?_, ?_⟩
  · intro h
    have hc := equivalence_coeff H a (1 : G)
    rw [h] at hc
    simp [a, q₀] at hc
  · have he : {q : G ⧸ H // a q ≠ 0} ≃ (PUnit : Type) := by
      refine
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ ⟨q₀, by simp [a]⟩
          left_inv := ?_
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      intro q
      apply Subtype.ext
      have hq := q.2
      by_contra hn
      have hne : (q : G ⧸ H) ≠ q₀ := fun h ↦ hn h.symm
      exact hq (by simp [a, hne])
    rw [equivalence_weight, Nat.card_congr he, show Nat.card (PUnit : Type) = 1 from Nat.card_unique,
      mul_one]

private lemma normal_generator_comm (H : Subgroup G) (hn : H.Normal) (y : BinaryAlgebra G) :
    subgroupSum H * y = y * subgroupSum H := by
  induction y using MonoidAlgebra.induction_on with
  | of g =>
      classical
      apply MonoidAlgebra.coeff_injective
      ext x
      change (subgroupSum H * MonoidAlgebra.single g 1).coeff x =
        (MonoidAlgebra.single g 1 * subgroupSum H).coeff x
      have hm : x * g⁻¹ ∈ H ↔ g⁻¹ * x ∈ H := by
        constructor
        · intro hx
          simpa [mul_assoc] using hn.conj_mem _ hx g⁻¹
        · intro hx
          simpa [mul_assoc] using hn.conj_mem _ hx g
      simp only [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
        one_mul, mul_one, subgroupSum_coeff, hm]
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

private lemma two_sided_iff (H : Subgroup G) : (groupCode H).IsTwoSided ↔ H.Normal := by
  constructor
  · intro ht
    constructor
    intro h hh g
    classical
    have hmem : subgroupSum H ∈ groupCode H := Ideal.mem_span_singleton_self _
    have hright : subgroupSum H * MonoidAlgebra.single g 1 ∈ groupCode H :=
      ht.mul_mem_of_left _ hmem
    have he : (g : G ⧸ H) = g * h := (QuotientGroup.mk_mul_of_mem g hh).symm
    have hc := coset_coeff H hright he
    simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one, mul_inv_cancel, subgroupSum_coeff,
      H.one_mem, if_true] at hc
    by_contra hg
    simp [hg] at hc
  · intro hn
    constructor
    intro w b hw
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    refine Ideal.mem_span_singleton'.mpr ⟨x * b, ?_⟩
    rw [mul_assoc, ← normal_generator_comm H hn b, ← mul_assoc]

end GroupIdealCode

open OMA.S_mo_424797 GroupIdealCode in
theorem OMA.solution : type_of% @OMA.S_mo_424797.main := by
  intro G _ _ H
  exact ⟨⟨cosetEquiv H, equivalence_coeff H, equivalence_weight H⟩,
    code_card H, weight_lower H, weight_attains H, two_sided_iff H⟩
