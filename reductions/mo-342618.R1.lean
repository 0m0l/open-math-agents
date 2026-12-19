import OMAStatements.S_mo_342618
import Mathlib.GroupTheory.Schreier
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.CharP.Algebra
import Mathlib.SetTheory.Cardinal.NatCard

/- Reduction credit: @bigdegenenergy. -/

namespace OMA.R_mo_342618_R1

universe u v

open OMA.S_mo_342618 (groupLength normalizedUnits)
open scoped commutatorElement

/-- The small central quotient case admits an absolute bound, even without
asking for either derived-length equality. Both hypotheses are stated for
small types; the combination transports finite groups and fields to finite
ordinal carriers. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (Subgroup.center G).index ≤ 16 →
    Nat.card (commutator G) ≤ 16 ^ (16 * 16 ^ 2 + 1)

/-- The remaining modular group algebra bound for central quotients of order
strictly greater than sixteen. -/
def H2 : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (K : Type) [Field K] [Finite K] [CharP K p],
    ∃ B : ℕ, ∀ (G : Type) [Group G] [Finite G],
      IsPGroup p G → (∃ x y : G, x * y ≠ y * x) →
      16 < (Subgroup.center G).index →
      (groupLength (normalizedUnits K G) = groupLength G ∨
        LieAlgebra.derivedLength K (MonoidAlgebra K (normalizedUnits K G)) =
          LieAlgebra.derivedLength K (MonoidAlgebra K G)) →
      Nat.card (commutator G) ≤ B

theorem card_commutatorSet_le_index_center_sq (G : Type v) [Group G] [Finite G] :
    Nat.card (commutatorSet G) ≤ (Subgroup.center G).index ^ 2 := by
  let Z := Subgroup.center G
  have hleft (a b z : G) (hz : z ∈ Z) : ⁅a * z, b⁆ = ⁅a, b⁆ := by
    have hc : ⁅z, b⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      ((Subgroup.mem_center_iff.mp hz b).symm)
    simp [commutatorElement_mul_left_eq_conj_mul, hc]
  have hright (a b z : G) (hz : z ∈ Z) : ⁅a, b * z⁆ = ⁅a, b⁆ := by
    have hc : ⁅a, z⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hz a)
    simp [commutatorElement_mul_right_eq_mul_conj, hc, mul_assoc]
  let f : (G ⧸ Z) × (G ⧸ Z) → commutatorSet G := fun q =>
    ⟨⁅q.1.out, q.2.out⁆, commutator_mem_commutatorSet _ _⟩
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.mp g.property
    refine ⟨(QuotientGroup.mk a, QuotientGroup.mk b), Subtype.ext ?_⟩
    change ⁅(QuotientGroup.mk a : G ⧸ Z).out, (QuotientGroup.mk b : G ⧸ Z).out⁆ = g.val
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z a
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul Z b
    rw [hz, hw, hleft _ _ _ z.property, hright _ _ _ w.property]
    exact hab
  simpa only [Nat.card_prod, ← Subgroup.index_eq_card, pow_two] using
    Nat.card_le_card_of_surjective f hf

/-- Schur's divisibility theorem and the bound on the number of commutator values
prove the small central quotient case. -/
theorem smallCentralQuotient : H1 := by
  intro G _ _ hi
  let n := (Subgroup.center G).index
  have hn : 0 < n := by
    change 0 < (Subgroup.center G).index
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  have hc : Nat.card (commutatorSet G) ≤ n ^ 2 := card_commutatorSet_le_index_center_sq G
  have he : n * Nat.card (commutatorSet G) + 1 ≤ 16 * 16 ^ 2 + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul hi (hc.trans (Nat.pow_le_pow_left hi 2)))
  calc
    Nat.card (commutator G) ≤ n ^ (n * Nat.card (commutatorSet G) + 1) :=
      Nat.le_of_dvd (pow_pos hn _) (Subgroup.card_commutator_dvd_index_center_pow G)
    _ ≤ 16 ^ (n * Nat.card (commutatorSet G) + 1) := Nat.pow_le_pow_left hi _
    _ ≤ 16 ^ (16 * 16 ^ 2 + 1) := Nat.pow_le_pow_right (by decide) he

private theorem groupLength_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    groupLength G = groupLength H := by
  unfold groupLength
  congr 1
  ext n
  change derivedSeries G n = ⊥ ↔ derivedSeries H n = ⊥
  constructor
  · intro h
    rw [← map_derivedSeries_eq (f := e.toMonoidHom) e.surjective n, h, Subgroup.map_bot]
  · intro h
    rw [← map_derivedSeries_eq (f := e.symm.toMonoidHom) e.symm.surjective n, h, Subgroup.map_bot]

private theorem card_commutator_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (commutator G) = Nat.card (commutator H) := by
  rw [← derivedSeries_one G, ← derivedSeries_one H,
    ← map_derivedSeries_eq (f := e.toMonoidHom) e.surjective 1]
  exact Nat.card_congr (e.subgroupMap (derivedSeries G 1)).toEquiv

private theorem lieDerivedSeries_preserved {R S A B : Type*} [CommRing R] [CommRing S]
    [LieRing A] [LieRing B] [LieAlgebra R A] [LieAlgebra S B]
    (e : R ≃+* S) (f : A ≃+ B)
    (hsmul : ∀ (r : R) (x : A), f (r • x) = e r • f x)
    (hlie : ∀ x y : A, f ⁅x, y⁆ = ⁅f x, f y⁆) (n : ℕ) :
    ∀ x ∈ LieAlgebra.derivedSeries R A n, f x ∈ LieAlgebra.derivedSeries S B n := by
  induction n with
  | zero => simp [LieAlgebra.derivedSeriesOfIdeal_zero]
  | succ n ih =>
    let J := LieAlgebra.derivedSeries S B (n + 1)
    let I : LieIdeal R A :=
      { carrier := {x | f x ∈ J}
        zero_mem' := by simpa only [Set.mem_setOf_eq, map_zero] using J.zero_mem
        add_mem' := by
          intro x y hx hy
          change f (x + y) ∈ J
          rw [map_add]
          exact J.add_mem hx hy
        smul_mem' := by
          intro r x hx
          change f (r • x) ∈ J
          rw [hsmul]
          exact J.smul_mem _ hx
        lie_mem := by
          intro x y hy
          change f ⁅x, y⁆ ∈ J
          rw [hlie]
          exact J.lie_mem hy }
    suffices h : LieAlgebra.derivedSeries R A (n + 1) ≤ I from fun x hx => h hx
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    rw [LieSubmodule.lie_le_iff]
    intro x hx y hy
    change f ⁅x, y⁆ ∈ J
    rw [hlie]
    change ⁅f x, f y⁆ ∈ LieAlgebra.derivedSeries S B (n + 1)
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie (ih x hx) (ih y hy)

private theorem lieLength_congr {R S A B : Type*} [CommRing R] [CommRing S]
    [LieRing A] [LieRing B] [LieAlgebra R A] [LieAlgebra S B]
    (e : R ≃+* S) (f : A ≃+ B)
    (hsmul : ∀ (r : R) (x : A), f (r • x) = e r • f x)
    (hlie : ∀ x y : A, f ⁅x, y⁆ = ⁅f x, f y⁆) :
    LieAlgebra.derivedLength R A = LieAlgebra.derivedLength S B := by
  have toBot {n : ℕ} (h : LieAlgebra.derivedSeries S B n = ⊥) :
      LieAlgebra.derivedSeries R A n = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hm := lieDerivedSeries_preserved e f hsmul hlie n x hx
    rw [h, LieSubmodule.mem_bot] at hm
    exact (LieSubmodule.mem_bot _).mpr (f.injective (hm.trans f.map_zero.symm))
  have backBot {n : ℕ} (h : LieAlgebra.derivedSeries R A n = ⊥) :
      LieAlgebra.derivedSeries S B n = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hs (r : S) (y : B) : f.symm (r • y) = e.symm r • f.symm y := by
      apply f.injective
      simp [hsmul]
    have hl (y z : B) : f.symm ⁅y, z⁆ = ⁅f.symm y, f.symm z⁆ := by
      apply f.injective
      simp [hlie]
    have hm := lieDerivedSeries_preserved e.symm f.symm hs hl n x hx
    rw [h, LieSubmodule.mem_bot] at hm
    exact (LieSubmodule.mem_bot _).mpr (f.symm.injective (hm.trans f.symm.map_zero.symm))
  unfold LieAlgebra.derivedLength LieAlgebra.derivedLengthOfIdeal
  congr 1
  ext n
  exact ⟨backBot, toBot⟩

section Transport

open OMA.S_mo_342618 (augmentation)
variable {K L G H : Type*} [Field K] [Field L] [Group G] [Group H]

private theorem algebraLength_congr (e : K ≃+* L) (d : G ≃* H) :
    LieAlgebra.derivedLength K (MonoidAlgebra K G) =
      LieAlgebra.derivedLength L (MonoidAlgebra L H) := by
  let f := (MonoidAlgebra.mapDomainRingEquiv K d).trans (MonoidAlgebra.mapRingEquiv H e)
  apply lieLength_congr e f.toAddEquiv
  · intro r x
    change f (r • x) = e r • f x
    simp only [Algebra.smul_def, map_mul]
    congr 1
    change f (MonoidAlgebra.single 1 r) = MonoidAlgebra.single 1 (e r)
    simp [f, MonoidAlgebra.mapDomainRingEquiv_single, MonoidAlgebra.mapRingEquiv_single]
  · intro x y
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

private theorem normalizedUnits_congr (e : K ≃+* L) (d : G ≃* H) :
    Nonempty (normalizedUnits K G ≃* normalizedUnits L H) := by
  let f := (MonoidAlgebra.mapDomainRingEquiv K d).trans (MonoidAlgebra.mapRingEquiv H e)
  let q := Units.mapEquiv f.toMulEquiv
  have hf (x : MonoidAlgebra K G) : augmentation L H (f x) = e (augmentation K G x) := by
    let a := (augmentation L H).toRingHom.comp f.toRingHom
    let b := e.toRingHom.comp (augmentation K G).toRingHom
    change a x = b x
    suffices he : a.toAddMonoidHom = b.toAddMonoidHom from DFunLike.congr_fun he x
    apply MonoidAlgebra.addMonoidHom_ext
    intro g r
    change augmentation L H (f (MonoidAlgebra.single g r)) =
      e (augmentation K G (MonoidAlgebra.single g r))
    simp [f, MonoidAlgebra.mapDomainRingEquiv_single, MonoidAlgebra.mapRingEquiv_single,
      augmentation, MonoidAlgebra.lift_single]
  have hmem (x : (MonoidAlgebra K G)ˣ) :
      q x ∈ normalizedUnits L H ↔ x ∈ normalizedUnits K G := by
    change Units.map (augmentation L H).toMonoidHom (q x) = 1 ↔
      Units.map (augmentation K G).toMonoidHom x = 1
    simp only [← Units.val_eq_one, Units.coe_map]
    change augmentation L H (f (x : MonoidAlgebra K G)) = 1 ↔
      augmentation K G (x : MonoidAlgebra K G) = 1
    rw [hf, ← e.map_one, e.injective.eq_iff]
  have hmap : (normalizedUnits K G).map q.toMonoidHom = normalizedUnits L H := by
    ext y
    obtain ⟨x, rfl⟩ := q.surjective y
    rw [hmem]
    constructor
    · rintro ⟨z, hz, he⟩
      exact q.injective he ▸ hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  exact ⟨(q.subgroupMap (normalizedUnits K G)).trans (MulEquiv.subgroupCongr hmap)⟩

end Transport

theorem main : H1 → H2 → type_of% @OMA.S_mo_342618.main := by
  intro h1 h2 p hp K _ _ _
  obtain ⟨L, ⟨e₀⟩⟩ : ∃ L : Type, Nonempty (K ≃ L) :=
    ⟨Fin (Nat.card K), ⟨Finite.equivFin K⟩⟩
  letI : Field L := e₀.symm.field
  let e : K ≃+* L := e₀.symm.ringEquiv.symm
  haveI : Finite L := Finite.of_equiv K e₀
  have : CharP L p := charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨B, hB⟩ := h2 p hp L
  refine ⟨max (16 ^ (16 * 16 ^ 2 + 1)) B, ?_⟩
  intro G _ _ hpG hnonab heq
  obtain ⟨H, ⟨d₀⟩⟩ : ∃ H : Type, Nonempty (G ≃ H) :=
    ⟨Fin (Nat.card G), ⟨Finite.equivFin G⟩⟩
  letI : Group H := d₀.symm.group
  let d : G ≃* H := d₀.symm.mulEquiv.symm
  haveI : Finite H := Finite.of_equiv G d₀
  rw [card_commutator_congr d]
  by_cases hi : (Subgroup.center H).index ≤ 16
  · exact (h1 H hi).trans (le_max_left _ _)
  · obtain ⟨x, y, hxy⟩ := hnonab
    have hH : ∃ a b : H, a * b ≠ b * a := by
      refine ⟨d x, d y, ?_⟩
      simpa only [← map_mul, ne_eq, d.injective.eq_iff] using hxy
    obtain ⟨q⟩ := normalizedUnits_congr e d
    have heqH := heq
    rw [groupLength_congr q, groupLength_congr d, algebraLength_congr e q,
      algebraLength_congr e d] at heqH
    exact (hB H (hpG.of_equiv d) hH (lt_of_not_ge hi) heqH).trans (le_max_right _ _)

end OMA.R_mo_342618_R1
