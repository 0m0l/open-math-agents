import OMAReductions.R_mo_331481_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_331481_R1_H2_R2_H1

open AddSubgroup Module
open scoped DirectSum

/-- The hom `k • id` and `nsmulAddMonoidHom k` are the same map, so their ranges
agree. This hands the goal to the Mathlib `nsmul` index API. -/
lemma range_eq (M : Type*) [AddCommGroup M] (k : ℕ) :
    ((k • AddMonoidHom.id M)).range = (nsmulAddMonoidHom (α := M) k).range := by
  have h : (k • AddMonoidHom.id M) = nsmulAddMonoidHom (α := M) k := by
    ext a
    simp [nsmulAddMonoidHom]
  rw [h]

/-- Transport the quotient order along an additive isomorphism. -/
lemma card_quot_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (k : ℕ) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) k).range)
      = Nat.card (B ⧸ (nsmulAddMonoidHom (α := B) k).range) := by
  have hmap :
      ((nsmulAddMonoidHom (α := A) k).range).map (e : A →+ B)
        = (nsmulAddMonoidHom (α := B) k).range := by
    ext b
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [nsmulAddMonoidHom, map_nsmul]⟩
    · rintro ⟨y, rfl⟩
      refine ⟨k • e.symm y, ⟨e.symm y, rfl⟩, ?_⟩
      simp [nsmulAddMonoidHom, map_nsmul]
  rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card, ← hmap,
    AddSubgroup.index_map_equiv]

/-- The multiplication-by-`k` range on a product splits as a product of ranges. -/
lemma range_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    (nsmulAddMonoidHom (α := A × B) k).range
      = (nsmulAddMonoidHom (α := A) k).range.prod (nsmulAddMonoidHom (α := B) k).range := by
  ext ab
  obtain ⟨x, y⟩ := ab
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    rw [AddSubgroup.mem_prod]
    exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩
  · rw [AddSubgroup.mem_prod]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext_iff.mpr ⟨ha, hb⟩⟩

/-- The quotient order on a product is the product of the quotient orders. -/
lemma card_quot_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    Nat.card ((A × B) ⧸ (nsmulAddMonoidHom (α := A × B) k).range)
      = Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) k).range)
        * Nat.card (B ⧸ (nsmulAddMonoidHom (α := B) k).range) := by
  rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card,
    range_prod, AddSubgroup.index_prod]

/-- On a free finitely generated `ℤ`-module the quotient order is `k ^ rank`. -/
lemma card_quot_free {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (k : ℕ) :
    Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) k).range) = k ^ (Module.finrank ℤ M) := by
  rw [← AddSubgroup.index_eq_card, AddSubgroup.index_range_nsmul]

/-- On a finite group the successive `l`-power quotient orders are eventually
constant: the subgroup orders `|lᵐ T|` are antitone in `m`, attain a minimum,
and Lagrange turns equal subgroup orders into equal quotient orders. -/
lemma torsion_stab (T : Type*) [AddCommGroup T] [Finite T] (l : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N,
      Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) (l ^ (m + 1))).range)
        = Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) (l ^ m)).range) := by
  set S : ℕ → AddSubgroup T := fun m => (nsmulAddMonoidHom (α := T) (l ^ m)).range with hS
  have hle : ∀ m, S (m + 1) ≤ S m := by
    intro m
    rintro _ ⟨x, rfl⟩
    refine ⟨l • x, ?_⟩
    show (l ^ m) • (l • x) = (l ^ (m + 1)) • x
    rw [pow_succ, mul_smul]
  set a : ℕ → ℕ := fun m => Nat.card (S m) with ha
  have hapos : ∀ m, 0 < a m := fun m => Nat.card_pos
  have haanti : ∀ m, a (m + 1) ≤ a m := fun m =>
    Nat.card_le_card_of_injective (AddSubgroup.inclusion (hle m))
      (AddSubgroup.inclusion_injective (hle m))
  have hanti : Antitone a := antitone_nat_of_succ_le haanti
  obtain ⟨N, hN⟩ : ∃ N, ∀ m, a N ≤ a m := by
    obtain ⟨v, hv, hmin⟩ := wellFounded_lt.has_min (Set.range a) ⟨a 0, 0, rfl⟩
    obtain ⟨N, rfl⟩ := hv
    exact ⟨N, fun m => not_lt.mp (fun hlt => hmin (a m) ⟨m, rfl⟩ hlt)⟩
  have hconst : ∀ j ≥ N, a j = a N := fun j hj => le_antisymm (hanti hj) (hN j)
  refine ⟨N, fun m hm => ?_⟩
  have hak : a (m + 1) = a m := by
    rw [hconst (m + 1) (le_trans hm (Nat.le_succ m)), hconst m hm]
  have lag : ∀ j, Nat.card (T ⧸ S j) * a j = Nat.card T := by
    intro j
    have hcm := AddSubgroup.card_mul_index (S j)
    rw [← AddSubgroup.index_eq_card, mul_comm]
    exact hcm
  have e1 := lag (m + 1)
  have e2 := lag m
  rw [hak] at e1
  exact Nat.eq_of_mul_eq_mul_right (hapos m) (e1.trans e2.symm)

end OMA.P_mo_331481_R1_H2_R2_H1

open OMA.P_mo_331481_R1_H2_R2_H1

/-- `H1`: for a finitely generated abelian group the successive `l`-power
quotient orders eventually grow by a fixed factor `l ^ d`, with `d` the free
rank, independent of the prime `l`. Pure group theory. -/
theorem OMA.solution : OMA.R_mo_331481_R1_H2_R2.H1 := by
  intro G hFG
  haveI : AddGroup.FG (G : Type _) := hFG
  obtain ⟨n, ι, instι, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (G := (G : Type _))
  haveI : Fintype ι := instι
  haveI : DecidableEq ι := Classical.decEq ι
  haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  haveI : Finite (DirectSum ι (fun i => ZMod (p i ^ e i))) :=
    Finite.of_equiv _ (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm
  have hfr : Module.finrank ℤ (Fin n →₀ ℤ) = n := by
    rw [Module.finrank_finsupp_self, Fintype.card_fin]
  refine ⟨n, fun l hl => ?_⟩
  obtain ⟨N, hN⟩ := torsion_stab (DirectSum ι (fun i => ZMod (p i ^ e i))) l
  refine ⟨N, fun m hm => ?_⟩
  rw [range_eq (G : Type _) (l ^ (m + 1)), range_eq (G : Type _) (l ^ m),
    card_quot_congr φ (l ^ (m + 1)), card_quot_congr φ (l ^ m),
    card_quot_prod (l ^ (m + 1)), card_quot_prod (l ^ m),
    card_quot_free (l ^ (m + 1)), card_quot_free (l ^ m),
    hfr, hN m hm, pow_succ l m]
  ring
