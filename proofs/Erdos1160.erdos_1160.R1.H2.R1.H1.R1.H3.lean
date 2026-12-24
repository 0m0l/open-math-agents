import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Direct proof of `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1.H3`:
`g 12 ≤ g 16 ∧ g 24 ≤ g 32 ∧ g 48 ≤ g 64`.

* `Erdos1160H3Lower` proves `5 ≤ g 16`, `24 ≤ g 32`, and `93 ≤ g 64` via explicit
  abelian groups (separated by `powCard`) and class-2 exponent-dividing-4 `F_2`-groups
  `C2G B` (20 of type `(3, 2)` for order 32; 59 of type `(4, 2)` and 27 of type `(3, 3)`
  for order 64, separated by strictly increasing kernel-checked isomorphism invariants).
* `Erdos1160H3Upper` proves `g 12 ≤ 5`, `g 24 ≤ 22`, and `g 48 ≤ 87` via a unified
  Sylow-3 trichotomy, elementary classification of 2-groups of order `4, 8, 16` via
  fiber-subsingleton predicates, Burnside Frattini-kernel bounds on `Aut(P)` (reusing
  `elem_abelian_frattini_quot`, `ker_frattini_isPGroup`, and elementary abelian vector-space
  isomorphisms adapted from `Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1`),
  the 2-orbit order-3 automorphism classification on `F_2^4`, and a 20-relation Coxeter
  normal form bounding central `C_2`-extensions of `S_4` by 4.
-/

namespace Erdos1160H3Lower

open CategoryTheory Erdos1160

private abbrev grpSetoid : Setoid FiniteGrp.{0} :=
  CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}

private lemma mulEquiv_of_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

private lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

private lemma classes_finite (k : ℕ) :
    (Quotient.mk grpSetoid '' {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient grpSetoid) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk grpSetoid (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]; split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]; rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  apply finiteGrp_iso_of_mulEquiv (G := G) (H := @FiniteGrp.of (Fin k) hex.choose _)
  exact {
    toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_mul' := fun x y => by
      show e (x * y) = hex.choose.mul (e x) (e y)
      rw [hex.choose_spec]
      change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp
  }

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictInc (b :: rest)

private lemma pairwise_lt_of_isStrictInc : ∀ l : List ℕ, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    have ht := pairwise_lt_of_isStrictInc (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ht⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ht).1 c hcr)

private lemma nodup_of_isStrictInc {l : List ℕ} (h : isStrictInc l = true) : l.Nodup :=
  (pairwise_lt_of_isStrictInc l h).imp (fun hab => ne_of_lt hab)

/-! ### Elementary `Finite`-polymorphic invariants -/

private noncomputable def powCard (G : Type) [Group G] [Finite G] (k : ℕ) : ℕ :=
  letI := Fintype.ofFinite G
  letI := Classical.decEq G
  (Finset.univ.filter fun x : G => x ^ k = 1).card

private lemma powCard_eq_fintype (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) :
    powCard G k = (Finset.univ.filter fun x : G => x ^ k = 1).card := by
  dsimp only [powCard]
  convert rfl

private lemma powCard_congr {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (k : ℕ) : powCard G k = powCard H k := by
  let := Fintype.ofFinite G; let := Fintype.ofFinite H
  let := Classical.decEq G; let := Classical.decEq H
  rw [powCard_eq_fintype, powCard_eq_fintype]
  refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← map_pow, hx, map_one]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_pow, hy, map_one]

private lemma powCard_prod (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H] (k : ℕ) :
    powCard (G × H) k = powCard G k * powCard H k := by
  let := Classical.decEq G; let := Classical.decEq H
  rw [powCard_eq_fintype (G × H), powCard_eq_fintype G, powCard_eq_fintype H, ← Finset.card_product]
  congr 1; ext ⟨x, y⟩; simp [Prod.ext_iff, Prod.pow_def]

private lemma powCard_mult_zmod (m k : ℕ) [NeZero m] :
    powCard (Multiplicative (ZMod m)) k = Nat.gcd m k := by
  let := Classical.decEq (Multiplicative (ZMod m))
  rw [powCard_eq_fintype]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have heq : (Finset.univ.filter fun x : Multiplicative (ZMod m) => x ^ k = 1).card =
      (Finset.univ.filter fun x : ZMod m => k • x = 0).card :=
    Finset.card_bij (fun x _ => Multiplicative.toAdd x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)
      (fun _ _ _ _ h => Multiplicative.toAdd.injective h)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨Multiplicative.ofAdd y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  rw [heq]
  set d := Nat.gcd m k
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  set q := m / d
  have hmq : d * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hmq
    exact hm.ne' hmq.symm
  have hcop : Nat.Coprime q (k / d) := Nat.coprime_div_gcd_div_gcd hdpos
  have hiff : ∀ x : ZMod m, k • x = 0 ↔ q ∣ x.val := fun x => by
    rw [nsmul_eq_mul, show (k : ZMod m) * x = ((k * x.val : ℕ) : ZMod m) by simp,
      ZMod.natCast_eq_zero_iff]
    have hkd : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
    generalize x.val = v
    constructor
    · intro h
      have h1 : d * q ∣ d * ((k / d) * v) := by
        rw [← mul_assoc, hmq, hkd]; exact h
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hdpos).mp h1)
    · rintro ⟨t, ht⟩
      refine ⟨(k / d) * t, ?_⟩
      calc k * v = (d * (k / d)) * (q * t) := by rw [hkd, ht]
        _ = (d * q) * ((k / d) * t) := by ring
        _ = m * ((k / d) * t) := by rw [hmq]
  have hbij : (Finset.univ.filter fun x : ZMod m => k • x = 0).card = (Finset.range d).card := by
    refine Finset.card_bij (fun x _ => x.val / q) ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hqpos).mpr (hmq.symm ▸ ZMod.val_lt x)
    · intro x₁ hx₁ x₂ hx₂ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply ZMod.val_injective
      rw [← Nat.div_mul_cancel ((hiff x₁).mp hx₁), ← Nat.div_mul_cancel ((hiff x₂).mp hx₂), he]
    · intro r hr; simp only [Finset.mem_range] at hr
      have hlt : r * q < m := (Nat.mul_lt_mul_of_pos_right hr hqpos).trans_eq hmq
      refine ⟨((r * q : ℕ) : ZMod m), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiff, ZMod.val_natCast_of_lt hlt]; exact ⟨r, by ring⟩
      · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel r hqpos]
  rw [hbij, Finset.card_range]

private lemma card_le_g_of_list {α : Type*} (n : ℕ) (l : List α)
    (toGrp : α → FiniteGrp.{0})
    (hcard : ∀ a ∈ l, Nat.card (toGrp a) = n)
    (hkey : ∃ f : FiniteGrp.{0} → ℕ,
      (∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → f G = f H) ∧
      (l.map (fun a => f (toGrp a))).Nodup) :
    l.length ≤ g n := by
  classical
  rcases hkey with ⟨f, hfinv, hnodup⟩
  have hqnodup : (l.map (fun a => Quotient.mk grpSetoid (toGrp a))).Nodup := by
    refine List.Nodup.of_map
      (Quotient.lift f (fun G H h => hfinv G H (mulEquiv_of_iso (Classical.choice h)))) ?_
    rw [List.map_map]; exact hnodup
  have hsub : ((l.map (fun a => Quotient.mk grpSetoid (toGrp a))).toFinset : Set (Quotient grpSetoid)) ⊆
      Quotient.mk grpSetoid '' {G : FiniteGrp.{0} | Nat.card G = n} := by
    intro q hq; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨a, ha, rfl⟩; exact ⟨toGrp a, hcard a ha, rfl⟩
  calc l.length
      = (l.map (fun a => Quotient.mk grpSetoid (toGrp a))).length := (List.length_map _).symm
    _ = (l.map (fun a => Quotient.mk grpSetoid (toGrp a))).toFinset.card :=
        (List.toFinset_card_of_nodup hqnodup).symm
    _ = ((l.map (fun a => Quotient.mk grpSetoid (toGrp a))).toFinset : Set (Quotient grpSetoid)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ g n := Set.ncard_le_ncard hsub (classes_finite n)

private lemma natCard_of (G : Type) [Group G] [Fintype G] :
    Nat.card (FiniteGrp.of G) = Fintype.card G := by
  change Nat.card G = Fintype.card G
  exact Nat.card_eq_fintype_card

private lemma card_mult_zmod (m : ℕ) [NeZero m] :
    Fintype.card (Multiplicative (ZMod m)) = m := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma g_16_ge_5 : 5 ≤ g 16 := by
  let ab16 : List FiniteGrp.{0} := [
    FiniteGrp.of (Multiplicative (ZMod 16)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)),
    FiniteGrp.of (Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
  ]
  refine card_le_g_of_list 16 ab16 id ?_ ?_
  · intro G hG
    simp only [ab16, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl <;>
      simp only [id_eq, natCard_of, Fintype.card_prod, card_mult_zmod]
  · refine ⟨fun G => powCard G 2 * 100 + powCard G 4,
      fun G H ⟨e⟩ => by dsimp only; rw [powCard_congr e 2, powCard_congr e 4], ?_⟩
    change [
      powCard (Multiplicative (ZMod 16)) 2 * 100 + powCard (Multiplicative (ZMod 16)) 4,
      powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) 4,
      powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) 2 * 100 + powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) 4,
      powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4,
      powCard (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4
    ].Nodup
    simp only [powCard_prod, powCard_mult_zmod]
    decide

/-! ### Full scalar group invariant (Finite-polymorphic) -/

private def fPair (a b : ℕ) : ℕ :=
  if a == 0 && b == 0 then 0
  else
    let x := (a * 4111 + b + 1) % 1000000007
    (x * x * x) % 1000000007

private def packKey (nZ nInv cc sw : ℕ) : ℕ :=
  ((nZ * 100 + nInv) * 20000000 + cc) * 10000000000 + sw

private noncomputable def centCard (G : Type) [Group G] [Fintype G] (g : G) : ℕ :=
  letI := Classical.decEq G
  (Finset.univ.filter fun h : G => g * h = h * g).card

private noncomputable def sqCard (G : Type) [Group G] [Fintype G] (z : G) : ℕ :=
  letI := Classical.decEq G
  (Finset.univ.filter fun g : G => g * g = z).card

private noncomputable def commCard (G : Type) [Group G] [Fintype G] (z : G) : ℕ :=
  letI := Classical.decEq G
  (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = z).card

private noncomputable def grpKeyF (G : Type) [Group G] [Fintype G] : ℕ :=
  letI := Classical.decEq G
  let nZ := (Finset.univ.filter fun g : G => centCard G g = Fintype.card G).card
  let nInv := (Finset.univ.filter fun g : G => g * g = 1).card
  let cc := ∑ g ∈ Finset.univ.filter (fun g : G => g * g = 1), (centCard G g) ^ 3
  let sw := ∑ z ∈ Finset.univ.filter (fun z : G => z ≠ 1), fPair (sqCard G z) (commCard G z)
  packKey nZ nInv cc sw

private noncomputable def grpKey (G : Type) [Group G] [Finite G] : ℕ :=
  @grpKeyF G _ (Fintype.ofFinite G)

private lemma grpKey_eq_fintype (G : Type) [Group G] [Fintype G] : grpKey G = grpKeyF G :=
  congrArg (@grpKeyF G _) (Subsingleton.elim _ _)

private lemma centCard_congr {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (g : G) : centCard H (e g) = centCard G g := by
  classical
  dsimp only [centCard]
  refine Finset.card_bij (fun h _ => e.symm h) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
  · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    apply e.injective; simpa [map_mul] using hh
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [← map_mul, hx], e.symm_apply_apply x⟩

private lemma sqCard_congr {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (z : G) : sqCard H (e z) = sqCard G z := by
  classical
  dsimp only [sqCard]
  refine Finset.card_bij (fun g _ => e.symm g) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
  · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    apply e.injective; simpa [map_mul] using hg
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [← map_mul, hx], e.symm_apply_apply x⟩

private lemma commCard_congr {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (z : G) : commCard H (e z) = commCard G z := by
  classical
  dsimp only [commCard]
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_
    (fun _ _ _ _ h => Prod.ext (e.symm.injective (Prod.mk.inj h).1) (e.symm.injective (Prod.mk.inj h).2)) ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    apply e.injective; simpa [map_mul, map_inv] using hp
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e q.1, e q.2), ?_, Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hq]

private lemma grpKey_congr {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) : grpKey G = grpKey H := by
  let := Fintype.ofFinite G; let := Fintype.ofFinite H
  classical
  rw [grpKey_eq_fintype, grpKey_eq_fintype]
  dsimp only [grpKeyF]
  have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv
  congr 1
  · refine Finset.card_bij (fun g _ => e g) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [centCard_congr e, ← hcard, hg]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := centCard_congr e (e.symm y); rw [e.apply_symm_apply] at h; rw [← h, hy, hcard]
  · refine Finset.card_bij (fun g _ => e g) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← map_mul, hg, map_one]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_mul, hy], e.apply_symm_apply y⟩
  · refine Finset.sum_nbij (fun g => e g) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← map_mul, hg, map_one]
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨e.symm y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_mul, hy, map_one]⟩), e.apply_symm_apply y⟩
    · intro g _; rw [centCard_congr e]
  · refine Finset.sum_nbij (fun z => e z) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro he; exact hz (e.injective (he.trans (map_one e).symm))
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨e.symm y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hy (e.symm.injective (he.trans (map_one e.symm).symm))⟩), e.apply_symm_apply y⟩
    · intro z _; rw [sqCard_congr e, commCard_congr e]

/-! ### Polymorphic `C2G` over `F_2` -/

private class XorGrp (α : Type) where
  zero : α
  xadd : α → α → α
  xadd_assoc : ∀ a b c, xadd (xadd a b) c = xadd a (xadd b c)
  xadd_comm : ∀ a b, xadd a b = xadd b a
  zero_xadd : ∀ a, xadd zero a = a
  xadd_self : ∀ a, xadd a a = zero

private lemma xadd_zero {α : Type} [XorGrp α] (a : α) : XorGrp.xadd a XorGrp.zero = a := by
  rw [XorGrp.xadd_comm, XorGrp.zero_xadd]

private lemma xadd_left_cancel {α : Type} [XorGrp α] {a b c : α}
    (h : XorGrp.xadd a b = XorGrp.xadd a c) : b = c := by
  have h1 := congrArg (XorGrp.xadd a) h
  simpa [← XorGrp.xadd_assoc, XorGrp.xadd_self, XorGrp.zero_xadd] using h1

private lemma xadd_eq_zero_iff {α : Type} [XorGrp α] {a b : α} :
    XorGrp.xadd a b = XorGrp.zero ↔ a = b :=
  ⟨fun h => (xadd_left_cancel (h.trans (XorGrp.xadd_self a).symm)).symm, fun h => h ▸ XorGrp.xadd_self a⟩

private instance : XorGrp Bool where
  zero := false
  xadd := xor
  xadd_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  xadd_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_xadd := fun a => by cases a <;> rfl
  xadd_self := fun a => by cases a <;> rfl

private instance {α β : Type} [XorGrp α] [XorGrp β] : XorGrp (α × β) where
  zero := (XorGrp.zero, XorGrp.zero)
  xadd p q := (XorGrp.xadd p.1 q.1, XorGrp.xadd p.2 q.2)
  xadd_assoc _p _q _r := Prod.ext (XorGrp.xadd_assoc _ _ _) (XorGrp.xadd_assoc _ _ _)
  xadd_comm _p _q := Prod.ext (XorGrp.xadd_comm _ _) (XorGrp.xadd_comm _ _)
  zero_xadd _p := Prod.ext (XorGrp.zero_xadd _) (XorGrp.zero_xadd _)
  xadd_self _p := Prod.ext (XorGrp.xadd_self _) (XorGrp.xadd_self _)

private structure BiAdd (X Y : Type) [XorGrp X] [XorGrp Y] where
  toFun : X → X → Y
  map_left : ∀ a b c, toFun (XorGrp.xadd a b) c = XorGrp.xadd (toFun a c) (toFun b c)
  map_right : ∀ a b c, toFun a (XorGrp.xadd b c) = XorGrp.xadd (toFun a b) (toFun a c)

private lemma BiAdd.zero_left {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (c : X) :
    B.toFun XorGrp.zero c = XorGrp.zero := by
  have h := B.map_left XorGrp.zero XorGrp.zero c
  rwa [XorGrp.zero_xadd, XorGrp.xadd_self] at h

private lemma BiAdd.zero_right {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (a : X) :
    B.toFun a XorGrp.zero = XorGrp.zero := by
  have h := B.map_right a XorGrp.zero XorGrp.zero
  rwa [XorGrp.zero_xadd, XorGrp.xadd_self] at h

private def BiAdd.alt {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (a b : X) : Y :=
  XorGrp.xadd (B.toFun a b) (B.toFun b a)

private structure C2G {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) where
  x : X
  y : Y

private lemma C2G.ext {X Y : Type} [XorGrp X] [XorGrp Y] {B : BiAdd X Y}
    {g h : C2G B} (hx : g.x = h.x) (hy : g.y = h.y) : g = h := by
  cases g; cases h; simp only [C2G.mk.injEq]; exact ⟨hx, hy⟩

private def C2G.equivProd {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) :
    C2G B ≃ X × Y where
  toFun g := (g.x, g.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance {X Y : Type} [XorGrp X] [XorGrp Y] [Fintype X] [Fintype Y] (B : BiAdd X Y) :
    Fintype (C2G B) := Fintype.ofEquiv (X × Y) (C2G.equivProd B).symm

private lemma C2G.card {X Y : Type} [XorGrp X] [XorGrp Y] [Fintype X] [Fintype Y] (B : BiAdd X Y) :
    Fintype.card (C2G B) = Fintype.card X * Fintype.card Y := by
  rw [Fintype.card_congr (C2G.equivProd B), Fintype.card_prod]

private instance {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) : Group (C2G B) where
  one := ⟨XorGrp.zero, XorGrp.zero⟩
  mul g h := ⟨XorGrp.xadd g.x h.x, XorGrp.xadd (XorGrp.xadd g.y h.y) (B.toFun g.x h.x)⟩
  inv g := ⟨g.x, XorGrp.xadd g.y (B.toFun g.x g.x)⟩
  mul_assoc a b c := by
    apply C2G.ext (XorGrp.xadd_assoc _ _ _)
    change XorGrp.xadd (XorGrp.xadd (XorGrp.xadd (XorGrp.xadd a.y b.y) (B.toFun a.x b.x)) c.y)
        (B.toFun (XorGrp.xadd a.x b.x) c.x) =
      XorGrp.xadd (XorGrp.xadd a.y (XorGrp.xadd (XorGrp.xadd b.y c.y) (B.toFun b.x c.x)))
        (B.toFun a.x (XorGrp.xadd b.x c.x))
    rw [B.map_left, B.map_right]; simp only [XorGrp.xadd_assoc]; congr 1
    rw [← XorGrp.xadd_assoc (B.toFun a.x b.x), XorGrp.xadd_comm (B.toFun a.x b.x) c.y,
      XorGrp.xadd_assoc]; congr 1
    rw [← XorGrp.xadd_assoc (B.toFun a.x b.x), ← XorGrp.xadd_assoc (B.toFun b.x c.x),
      XorGrp.xadd_comm (B.toFun b.x c.x) (B.toFun a.x b.x)]
    simp only [XorGrp.xadd_assoc]; rw [XorGrp.xadd_comm (B.toFun a.x c.x) (B.toFun b.x c.x)]
  one_mul a := C2G.ext (XorGrp.zero_xadd _) (by
    change XorGrp.xadd (XorGrp.xadd XorGrp.zero a.y) (B.toFun XorGrp.zero a.x) = a.y
    rw [XorGrp.zero_xadd, B.zero_left, xadd_zero])
  mul_one a := C2G.ext (xadd_zero _) (by
    change XorGrp.xadd (XorGrp.xadd a.y XorGrp.zero) (B.toFun a.x XorGrp.zero) = a.y
    rw [xadd_zero, B.zero_right, xadd_zero])
  inv_mul_cancel a := C2G.ext (XorGrp.xadd_self _) (by
    change XorGrp.xadd (XorGrp.xadd (XorGrp.xadd a.y (B.toFun a.x a.x)) a.y) (B.toFun a.x a.x) = XorGrp.zero
    rw [XorGrp.xadd_assoc]
    exact XorGrp.xadd_self _)

private lemma C2G.sq_eq {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g : C2G B) :
    g * g = ⟨XorGrp.zero, B.toFun g.x g.x⟩ :=
  C2G.ext (XorGrp.xadd_self _) (by dsimp only [HMul.hMul, Mul.mul]; rw [XorGrp.xadd_self, XorGrp.zero_xadd])

private lemma C2G.pow_four_eq_one {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g : C2G B) :
    g ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, C2G.sq_eq, C2G.sq_eq]
  exact C2G.ext rfl (B.zero_left _)

private lemma C2G.comm_iff {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g h : C2G B) :
    g * h = h * g ↔ B.alt g.x h.x = XorGrp.zero := by
  constructor
  · intro he
    have hy : XorGrp.xadd (XorGrp.xadd g.y h.y) (B.toFun g.x h.x) =
        XorGrp.xadd (XorGrp.xadd h.y g.y) (B.toFun h.x g.x) := congrArg C2G.y he
    rw [XorGrp.xadd_comm h.y g.y] at hy
    exact xadd_eq_zero_iff.mpr (xadd_left_cancel hy)
  · intro ha
    exact C2G.ext (XorGrp.xadd_comm _ _) (by
      dsimp only [HMul.hMul, Mul.mul]; rw [XorGrp.xadd_comm g.y h.y, xadd_eq_zero_iff.mp ha])

private lemma C2G.commutator_eq {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g h : C2G B) :
    g * h * g⁻¹ * h⁻¹ = ⟨XorGrp.zero, B.alt g.x h.x⟩ := by
  rw [mul_assoc (g * h)]
  apply C2G.ext (XorGrp.xadd_self _)
  change XorGrp.xadd
    (XorGrp.xadd
      (XorGrp.xadd (XorGrp.xadd g.y h.y) (B.toFun g.x h.x))
      (XorGrp.xadd (XorGrp.xadd (XorGrp.xadd g.y (B.toFun g.x g.x))
        (XorGrp.xadd h.y (B.toFun h.x h.x))) (B.toFun g.x h.x)))
    (B.toFun (XorGrp.xadd g.x h.x) (XorGrp.xadd g.x h.x)) =
    XorGrp.xadd (B.toFun g.x h.x) (B.toFun h.x g.x)
  have x4 : ∀ p q r s : Y, XorGrp.xadd (XorGrp.xadd p q) (XorGrp.xadd r s) =
      XorGrp.xadd (XorGrp.xadd p r) (XorGrp.xadd q s) := fun p q r s => by
    simp only [XorGrp.xadd_assoc]; congr 1
    rw [← XorGrp.xadd_assoc q, XorGrp.xadd_comm q r, XorGrp.xadd_assoc]
  rw [x4 g.y (B.toFun g.x g.x) h.y (B.toFun h.x h.x),
      x4 (XorGrp.xadd g.y h.y) (B.toFun g.x h.x) _ (B.toFun g.x h.x),
      XorGrp.xadd_self, xadd_zero,
      ← XorGrp.xadd_assoc, XorGrp.xadd_self, XorGrp.zero_xadd,
      B.map_left, B.map_right, B.map_right,
      x4 (B.toFun g.x g.x) (B.toFun g.x h.x) (B.toFun h.x g.x) (B.toFun h.x h.x),
      XorGrp.xadd_comm (B.toFun g.x g.x) (B.toFun h.x g.x),
      x4 (B.toFun h.x g.x) (B.toFun g.x g.x) (B.toFun g.x h.x) (B.toFun h.x h.x),
      XorGrp.xadd_comm (XorGrp.xadd (B.toFun h.x g.x) (B.toFun g.x h.x)),
      ← XorGrp.xadd_assoc, XorGrp.xadd_self, XorGrp.zero_xadd, XorGrp.xadd_comm]

private lemma C2G.grpKey_eq {X Y : Type} [XorGrp X] [XorGrp Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (B : BiAdd X Y) :
    let cX : X → ℕ := fun x => (Finset.univ.filter fun x' : X => B.alt x x' = XorGrp.zero).card
    let sqX : Y → ℕ := fun v => (Finset.univ.filter fun x : X => B.toFun x x = v).card
    let wX : Y → ℕ := fun v => (Finset.univ.filter fun p : X × X => B.alt p.1 p.2 = v).card
    let S := Fintype.card Y
    grpKey (C2G B) = packKey
      (S * (Finset.univ.filter fun x : X => cX x = Fintype.card X).card)
      (S * (Finset.univ.filter fun x : X => B.toFun x x = XorGrp.zero).card)
      (S * ∑ x ∈ Finset.univ.filter (fun x : X => B.toFun x x = XorGrp.zero), (S * cX x) ^ 3)
      (∑ v ∈ Finset.univ.filter (fun v : Y => v ≠ XorGrp.zero), fPair (S * sqX v) (S * S * wX v)) := by
  classical
  rw [grpKey_eq_fintype]
  intro cX sqX wX S
  have hSpos : 0 < S := Fintype.card_pos_iff.mpr ⟨XorGrp.zero⟩
  have hcent : ∀ g : C2G B, centCard (C2G B) g = S * cX g.x := fun g => by
    dsimp only [centCard, cX, S]; rw [← Finset.card_univ (α := Y), ← Finset.card_product]
    refine Finset.card_bij (fun h _ => (h.y, h.x)) ?_
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
    · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hh ⊢
      exact (C2G.comm_iff B g h).mp hh
    · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨x, y⟩, by simp [C2G.comm_iff, hp], rfl⟩
  have hsq : ∀ z : C2G B, sqCard (C2G B) z = if z.x = XorGrp.zero then S * sqX z.y else 0 := fun z => by
    dsimp only [sqCard, sqX, S]; split_ifs with hz
    · rw [← Finset.card_univ (α := Y), ← Finset.card_product]
      refine Finset.card_bij (fun g _ => (g.y, g.x)) ?_
        (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
        rw [C2G.sq_eq] at hg; exact congrArg C2G.y hg
      · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact ⟨⟨x, y⟩, by simp [C2G.sq_eq]; exact C2G.ext hz.symm hp, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg; rw [C2G.sq_eq] at hg; exact hz (congrArg C2G.x hg).symm
  have hcomm : ∀ z : C2G B, commCard (C2G B) z = if z.x = XorGrp.zero then S * S * wX z.y else 0 := fun z => by
    dsimp only [commCard, wX, S]; split_ifs with hz
    · rw [show Fintype.card Y * Fintype.card Y = (Finset.univ (α := Y × Y)).card by simp [Fintype.card_prod],
        ← Finset.card_product]
      refine Finset.card_bij (fun p _ => ((p.1.y, p.2.y), (p.1.x, p.2.x))) ?_
        (fun _ _ _ _ he => let h1 := Prod.mk.inj he
          Prod.ext (C2G.ext (Prod.mk.inj h1.2).1 (Prod.mk.inj h1.1).1)
            (C2G.ext (Prod.mk.inj h1.2).2 (Prod.mk.inj h1.1).2)) ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
        rw [C2G.commutator_eq] at hp; exact congrArg C2G.y hp
      · rintro ⟨⟨y₁, y₂⟩, ⟨x₁, x₂⟩⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact ⟨(⟨x₁, y₁⟩, ⟨x₂, y₂⟩), by simp [C2G.commutator_eq]; exact C2G.ext hz.symm hp, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rw [C2G.commutator_eq] at hp; exact hz (congrArg C2G.x hp).symm
  dsimp only [grpKeyF]; congr 1
  · rw [show S = (Finset.univ (α := Y)).card from Finset.card_univ.symm, ← Finset.card_product]
    refine Finset.card_bij (fun g _ => (g.y, g.x)) ?_
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
      rw [hcent, C2G.card, mul_comm (Fintype.card X) S] at hg; exact Nat.eq_of_mul_eq_mul_left hSpos hg
    · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨x, y⟩, by simp [hcent, C2G.card, hp, mul_comm, S], rfl⟩
  · rw [show S = (Finset.univ (α := Y)).card from Finset.card_univ.symm, ← Finset.card_product]
    refine Finset.card_bij (fun g _ => (g.y, g.x)) ?_
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
      rw [C2G.sq_eq] at hg; exact congrArg C2G.y hg
    · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨x, y⟩, by simp [C2G.sq_eq]; exact C2G.ext rfl hp, rfl⟩
  · have hsum := Finset.sum_nbij (s := Finset.univ.filter (fun g : C2G B => g * g = 1))
      (t := (Finset.univ (α := Y)) ×ˢ (Finset.univ.filter fun x : X => B.toFun x x = XorGrp.zero))
      (f := fun g : C2G B => (centCard (C2G B) g) ^ 3)
      (g := fun p : Y × X => (S * cX p.2) ^ 3)
      (i := fun g => (g.y, g.x))
      (fun g hg => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
        rw [C2G.sq_eq] at hg; exact congrArg C2G.y hg)
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)
      (fun ⟨y, x⟩ hp => by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        exact ⟨⟨x, y⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [C2G.sq_eq]; exact C2G.ext rfl hp⟩), rfl⟩)
      (fun g _ => by dsimp only; rw [hcent])
    rw [hsum, Finset.sum_product]; dsimp only; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have hzero : ∀ z : C2G B, z.x ≠ XorGrp.zero → fPair (sqCard (C2G B) z) (commCard (C2G B) z) = 0 := by
      intro z hz; rw [hsq, hcomm, if_neg hz, if_neg hz]; rfl
    rw [← Finset.sum_filter_of_ne (p := fun z : C2G B => z.x = XorGrp.zero) (fun z _ hne => by
      by_contra h; exact hne (hzero z h)), Finset.filter_filter]
    refine Finset.sum_nbij (fun z : C2G B => z.y) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro hy; exact hz.1 (C2G.ext hz.2 hy)
    · intro z₁ hz₁ z₂ hz₂ he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      exact C2G.ext (hz₁.2.trans hz₂.2.symm) he
    · intro v hv; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨⟨XorGrp.zero, v⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hv (congrArg C2G.y h), rfl⟩), rfl⟩
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hsq, hcomm, if_pos hz.2, if_pos hz.2]

/-! ### Fast Bool-struct evaluators (zero Nat division in inner loops) -/

private abbrev Vec2 := Bool × Bool
private abbrev Vec3 := Bool × Bool × Bool
private abbrev Vec4 := Bool × Bool × Bool × Bool

private structure Mat3 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b11 : Bool
  b12 : Bool
  b22 : Bool

private structure Mat4 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b22 : Bool
  b23 : Bool
  b33 : Bool

private def allVec2NZ : List Vec2 := [(true, false), (false, true), (true, true)]
private def allVec3 : List Vec3 :=
  [(false, false, false), (true, false, false), (false, true, false), (true, true, false),
   (false, false, true), (true, false, true), (false, true, true), (true, true, true)]
private def allVec3NZ : List Vec3 :=
  [(true, false, false), (false, true, false), (true, true, false),
   (false, false, true), (true, false, true), (false, true, true), (true, true, true)]
private def allVec4 : List Vec4 :=
  [(false,false,false,false), (true,false,false,false), (false,true,false,false), (true,true,false,false),
   (false,false,true,false),  (true,false,true,false),  (false,true,true,false),  (true,true,true,false),
   (false,false,false,true),  (true,false,false,true),  (false,true,false,true),  (true,true,false,true),
   (false,false,true,true),   (true,false,true,true),   (false,true,true,true),   (true,true,true,true)]

private lemma toFinset_allVec2NZ : allVec2NZ.toFinset = Finset.univ.filter (· ≠ (false, false)) := by decide
private lemma nodup_allVec2NZ : allVec2NZ.Nodup := by decide
private lemma toFinset_allVec3 : allVec3.toFinset = Finset.univ := by decide
private lemma nodup_allVec3 : allVec3.Nodup := by decide
private lemma toFinset_allVec3NZ : allVec3NZ.toFinset = Finset.univ.filter (· ≠ (false, false, false)) := by decide
private lemma nodup_allVec3NZ : allVec3NZ.Nodup := by decide
private lemma toFinset_allVec4 : allVec4.toFinset = Finset.univ := by decide
private lemma nodup_allVec4 : allVec4.Nodup := by decide

private lemma list_sum_eq_finset_sum {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hl.1]), ih hl.2]

private lemma list_countP_eq_filter_card {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (p : α → Bool) :
    l.countP p = (l.toFinset.filter (fun x => p x = true)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    cases hpa : p a <;> simp [hl.1, ih hl.2, Nat.add_comm]

private lemma bool_term_add_left (m a b c : Bool) :
    (m && xor a b && c) = xor (m && a && c) (m && b && c) := by
  cases m <;> cases a <;> cases b <;> cases c <;> rfl

private lemma bool_term_add_right (m a b c : Bool) :
    (m && a && xor b c) = xor (m && a && b) (m && a && c) := by
  cases m <;> cases a <;> cases b <;> cases c <;> rfl

private lemma xor_interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def evalMat3 (m : Mat3) (x y : Vec3) : Bool :=
  xor (xor (m.b00 && x.1 && y.1) (xor (m.b01 && x.1 && y.2.1) (m.b02 && x.1 && y.2.2)))
      (xor (m.b11 && x.2.1 && y.2.1) (xor (m.b12 && x.2.1 && y.2.2) (m.b22 && x.2.2 && y.2.2)))

private lemma evalMat3_left (m : Mat3) (a b y : Vec3) :
    evalMat3 m (XorGrp.xadd a b) y = xor (evalMat3 m a y) (evalMat3 m b y) := by
  simp only [evalMat3, XorGrp.xadd, bool_term_add_left]; simp only [xor_interchange]

private lemma evalMat3_right (m : Mat3) (x a b : Vec3) :
    evalMat3 m x (XorGrp.xadd a b) = xor (evalMat3 m x a) (evalMat3 m x b) := by
  simp only [evalMat3, XorGrp.xadd, bool_term_add_right]; simp only [xor_interchange]

private def bi32 (m0 m1 : Mat3) : BiAdd Vec3 Vec2 where
  toFun x y := (evalMat3 m0 x y, evalMat3 m1 x y)
  map_left a b y := Prod.ext (evalMat3_left m0 a b y) (evalMat3_left m1 a b y)
  map_right x a b := Prod.ext (evalMat3_right m0 x a b) (evalMat3_right m1 x a b)

private def bi33 (m0 m1 m2 : Mat3) : BiAdd Vec3 Vec3 where
  toFun x y := (evalMat3 m0 x y, evalMat3 m1 x y, evalMat3 m2 x y)
  map_left a b y := Prod.ext (evalMat3_left m0 a b y) (Prod.ext (evalMat3_left m1 a b y) (evalMat3_left m2 a b y))
  map_right x a b := Prod.ext (evalMat3_right m0 x a b) (Prod.ext (evalMat3_right m1 x a b) (evalMat3_right m2 x a b))

private def evalMat4 (m : Mat4) (x y : Vec4) : Bool :=
  let r0 := xor (xor (m.b00 && x.1 && y.1) (m.b01 && x.1 && y.2.1))
                (xor (m.b02 && x.1 && y.2.2.1) (m.b03 && x.1 && y.2.2.2))
  let r1 := xor (m.b11 && x.2.1 && y.2.1)
                (xor (m.b12 && x.2.1 && y.2.2.1) (m.b13 && x.2.1 && y.2.2.2))
  let r2 := xor (m.b22 && x.2.2.1 && y.2.2.1)
                (xor (m.b23 && x.2.2.1 && y.2.2.2) (m.b33 && x.2.2.2 && y.2.2.2))
  xor r0 (xor r1 r2)

private lemma evalMat4_left (m : Mat4) (a b y : Vec4) :
    evalMat4 m (XorGrp.xadd a b) y = xor (evalMat4 m a y) (evalMat4 m b y) := by
  simp only [evalMat4, XorGrp.xadd, bool_term_add_left]; simp only [xor_interchange]

private lemma evalMat4_right (m : Mat4) (x a b : Vec4) :
    evalMat4 m x (XorGrp.xadd a b) = xor (evalMat4 m x a) (evalMat4 m x b) := by
  simp only [evalMat4, XorGrp.xadd, bool_term_add_right]; simp only [xor_interchange]

private def bi42 (m0 m1 : Mat4) : BiAdd Vec4 Vec2 where
  toFun x y := (evalMat4 m0 x y, evalMat4 m1 x y)
  map_left a b y := Prod.ext (evalMat4_left m0 a b y) (evalMat4_left m1 a b y)
  map_right x a b := Prod.ext (evalMat4_right m0 x a b) (evalMat4_right m1 x a b)

-- O(1) dot-product fiber formulas for Vec3 (dot3) and Vec4 (dot4)
private def dot3 (r y : Vec3) : Bool :=
  xor (r.1 && y.1) (xor (r.2.1 && y.2.1) (r.2.2 && y.2.2))

private def altRow3 (m : Mat3) (x : Vec3) : Vec3 :=
  ( xor (m.b01 && x.2.1) (m.b02 && x.2.2),
    xor (m.b01 && x.1) (m.b12 && x.2.2),
    xor (m.b02 && x.1) (m.b12 && x.2.1) )

private lemma xor_evalMat3_eq_dot3 (m : Mat3) (x y : Vec3) :
    xor (evalMat3 m x y) (evalMat3 m y x) = dot3 (altRow3 m x) y := by
  rcases m with ⟨b00,b01,b02,b11,b12,b22⟩
  rcases x with ⟨x0,x1,x2⟩; rcases y with ⟨y0,y1,y2⟩
  simp only [evalMat3, dot3, altRow3, Bool.and_xor_distrib_right]
  have hterm : ∀ b u v : Bool, (b && v && u) = (b && u && v) := fun b u v => by
    cases b <;> cases u <;> cases v <;> rfl
  rw [hterm b00 y0 x0, hterm b01 y0 x1, hterm b02 y0 x2,
      hterm b11 y1 x1, hterm b12 y1 x2, hterm b22 y2 x2]
  have hcan3 : ∀ d0 d1 d2 a1 a2 a3 a4 a5 a6 : Bool,
      xor (xor (xor d0 (xor a1 a2)) (xor d1 (xor a3 d2)))
          (xor (xor d0 (xor a4 a5)) (xor d1 (xor a6 d2))) =
      xor (xor a4 a5) (xor (xor a1 a6) (xor a2 a3)) := by
    intro d0 d1 d2 a1 a2 a3 a4 a5 a6
    have hd : ∀ u v w : Bool, xor (xor u v) (xor u w) = xor v w := by decide
    have hdr : ∀ u v w : Bool, xor (xor v u) (xor w u) = xor v w := by decide
    rw [xor_interchange, hd d0, hd d1, hdr d2]
    revert a1 a2 a3 a4 a5 a6; decide
  exact hcan3 _ _ _ _ _ _ _ _ _

private def dot4 (r y : Vec4) : Bool :=
  xor (xor (r.1 && y.1) (r.2.1 && y.2.1)) (xor (r.2.2.1 && y.2.2.1) (r.2.2.2 && y.2.2.2))

private def altRow4 (m : Mat4) (x : Vec4) : Vec4 :=
  ( xor (m.b01 && x.2.1) (xor (m.b02 && x.2.2.1) (m.b03 && x.2.2.2)),
    xor (m.b01 && x.1) (xor (m.b12 && x.2.2.1) (m.b13 && x.2.2.2)),
    xor (m.b02 && x.1) (xor (m.b12 && x.2.1) (m.b23 && x.2.2.2)),
    xor (m.b03 && x.1) (xor (m.b13 && x.2.1) (m.b23 && x.2.2.1)) )

private lemma xor_evalMat4_eq_dot4 (m : Mat4) (x y : Vec4) :
    xor (evalMat4 m x y) (evalMat4 m y x) = dot4 (altRow4 m x) y := by
  rcases m with ⟨b00,b01,b02,b03,b11,b12,b13,b22,b23,b33⟩
  rcases x with ⟨x0,x1,x2,x3⟩; rcases y with ⟨y0,y1,y2,y3⟩
  simp only [evalMat4, dot4, altRow4, Bool.and_xor_distrib_right]
  have hterm : ∀ b u v : Bool, (b && v && u) = (b && u && v) := fun b u v => by
    cases b <;> cases u <;> cases v <;> rfl
  rw [hterm b00 y0 x0, hterm b01 y0 x1, hterm b02 y0 x2, hterm b03 y0 x3,
      hterm b11 y1 x1, hterm b12 y1 x2, hterm b13 y1 x3,
      hterm b22 y2 x2, hterm b23 y2 x3, hterm b33 y3 x3]
  have hcan4 : ∀ d0 d1 d2 d3 p01 p02 p03 p12 p13 p23 q01 q02 q03 q12 q13 q23 : Bool,
      xor (xor (xor (xor d0 p01) (xor p02 p03)) (xor (xor d1 (xor p12 p13)) (xor d2 (xor p23 d3))))
          (xor (xor (xor d0 q01) (xor q02 q03)) (xor (xor d1 (xor q12 q13)) (xor d2 (xor q23 d3)))) =
      xor (xor (xor q01 (xor q02 q03)) (xor p01 (xor q12 q13)))
          (xor (xor p02 (xor p12 q23)) (xor p03 (xor p13 p23))) := by
    let φ : Bool → ZMod 2 := fun b => if b then 1 else 0
    have hφ_inj : Function.Injective φ := by decide
    have hφ_xor : ∀ a b : Bool, φ (xor a b) = φ a + φ b := by decide
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    intro d0 d1 d2 d3 p01 p02 p03 p12 p13 p23 q01 q02 q03 q12 q13 q23
    apply hφ_inj
    simp only [hφ_xor]
    have hkill : ∀ z : ZMod 2, (2 : ZMod 2) * z = 0 := by decide
    calc φ d0 + φ p01 + (φ p02 + φ p03) + (φ d1 + (φ p12 + φ p13) + (φ d2 + (φ p23 + φ d3))) +
          (φ d0 + φ q01 + (φ q02 + φ q03) + (φ d1 + (φ q12 + φ q13) + (φ d2 + (φ q23 + φ d3))))
        = 2 * φ d0 + 2 * φ d1 + 2 * φ d2 + 2 * φ d3 +
          (φ q01 + (φ q02 + φ q03) + (φ p01 + (φ q12 + φ q13)) +
            (φ p02 + (φ p12 + φ q23) + (φ p03 + (φ p13 + φ p23)))) := by ring
      _ = φ q01 + (φ q02 + φ q03) + (φ p01 + (φ q12 + φ q13)) +
            (φ p02 + (φ p12 + φ q23) + (φ p03 + (φ p13 + φ p23))) := by
          simp only [hkill, zero_add]
  exact hcan4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private def fiber4 (r0 r1 : Vec4) (v : Vec2) : ℕ :=
  let z : Vec4 := (false, false, false, false)
  if r0 == z && r1 == z then (if v == (false, false) then 16 else 0)
  else if r1 == z then (if v.2 == false then 8 else 0)
  else if r0 == z then (if v.1 == false then 8 else 0)
  else if r0 == r1 then (if v.1 == v.2 then 8 else 0)
  else 4

private lemma card_dot4_eq (r : Vec4) (hr : r ≠ (false, false, false, false)) (b : Bool) :
    (Finset.univ.filter fun y : Vec4 => dot4 r y = b).card = 8 := by
  have hflip : ∃ f : Vec4 → Vec4, (∀ y, f (f y) = y) ∧ (∀ y, dot4 r (f y) = !(dot4 r y)) := by
    rcases r with ⟨r0, r1, r2, r3⟩
    by_cases h0 : r0 = true
    · subst h0; refine ⟨fun y => (!y.1, y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_⟩
      rintro ⟨a,b1,c,d⟩; simp [dot4]
    · by_cases h1 : r1 = true
      · subst h1; refine ⟨fun y => (y.1, !y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_⟩
        rintro ⟨a,b1,c,d⟩; simp [dot4]
      · by_cases h2 : r2 = true
        · subst h2; refine ⟨fun y => (y.1, y.2.1, !y.2.2.1, y.2.2.2), fun _ => by simp, ?_⟩
          rintro ⟨a,b1,c,d⟩; simp [dot4]
        · have h3 : r3 = true := by cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> simp_all
          subst h3; refine ⟨fun y => (y.1, y.2.1, y.2.2.1, !y.2.2.2), fun _ => by simp, ?_⟩
          rintro ⟨a,b1,c,d⟩; simp [dot4]
  rcases hflip with ⟨f, hinv, hdot⟩
  have heq : (Finset.univ.filter fun y : Vec4 => dot4 r y = b).card =
      (Finset.univ.filter fun y : Vec4 => dot4 r y = !b).card :=
    Finset.card_bij (fun y _ => f y)
      (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rw [hdot, hy])
      (fun _ _ _ _ h => by have := congrArg f h; rwa [hinv, hinv] at this)
      (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                      exact ⟨f y, by simp [hdot, hy], hinv y⟩)
  have hsum : (Finset.univ.filter fun y : Vec4 => dot4 r y = b).card +
      (Finset.univ.filter fun y : Vec4 => dot4 r y = !b).card = 16 := by
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter fun y : Vec4 => dot4 r y = b) ∪
          (Finset.univ.filter fun y : Vec4 => dot4 r y = !b) = Finset.univ := by
        ext y; simp; cases dot4 r y <;> cases b <;> decide
      rw [this]; decide
    · rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases b <;> simp at h2
  omega

private lemma card_dot4_pair_indep (r0 r1 : Vec4)
    (h0 : r0 ≠ (false, false, false, false)) (h1 : r1 ≠ (false, false, false, false))
    (hne : r0 ≠ r1) (b0 b1 : Bool) :
    (Finset.univ.filter fun y : Vec4 => dot4 r0 y = b0 ∧ dot4 r1 y = b1).card = 4 := by
  have flip_only : ∀ (u v : Vec4), (u.1 = true ∧ v.1 = false) ∨ (u.2.1 = true ∧ v.2.1 = false) ∨
      (u.2.2.1 = true ∧ v.2.2.1 = false) ∨ (u.2.2.2 = true ∧ v.2.2.2 = false) →
      ∃ f : Vec4 → Vec4, (∀ y, f (f y) = y) ∧ (∀ y, dot4 u (f y) = !(dot4 u y)) ∧ (∀ y, dot4 v (f y) = dot4 v y) := by
    intro ⟨u0,u1,u2,u3⟩ ⟨v0,v1,v2,v3⟩ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun y => (!y.1, y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
    · refine ⟨fun y => (y.1, !y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
    · refine ⟨fun y => (y.1, y.2.1, !y.2.2.1, y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
    · refine ⟨fun y => (y.1, y.2.1, y.2.2.1, !y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
  have half_of_flip : ∀ (u v : Vec4) (hv : v ≠ (false, false, false, false)) (bu bv : Bool),
      (∃ f : Vec4 → Vec4, (∀ y, f (f y) = y) ∧ (∀ y, dot4 u (f y) = !(dot4 u y)) ∧ (∀ y, dot4 v (f y) = dot4 v y)) →
      (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv).card = 4 := by
    rintro u v hv bu bv ⟨f, hinv, hdu, hdv⟩
    have heq : (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv).card =
        (Finset.univ.filter fun y : Vec4 => dot4 u y = !bu ∧ dot4 v y = bv).card :=
      Finset.card_bij (fun y _ => f y)
        (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact ⟨by rw [hdu, hy.1], by rw [hdv, hy.2]⟩)
        (fun _ _ _ _ h => by have := congrArg f h; rwa [hinv, hinv] at this)
        (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                        exact ⟨f y, by simp [hdu, hdv, hy.1, hy.2], hinv y⟩)
    have hsum : (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv).card +
        (Finset.univ.filter fun y : Vec4 => dot4 u y = !bu ∧ dot4 v y = bv).card = 8 := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv) ∪
            (Finset.univ.filter fun y : Vec4 => dot4 u y = !bu ∧ dot4 v y = bv) =
            Finset.univ.filter (fun y : Vec4 => dot4 v y = bv) := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h, fun h => by cases dot4 u y <;> cases bu <;> simp [h]⟩
        rw [this]; exact card_dot4_eq v hv bv
      · rw [Finset.disjoint_left]; intro y h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1] at h2; cases bu <;> simp at h2
    omega
  have hdiff : ((r0.1 = true ∧ r1.1 = false) ∨ (r0.2.1 = true ∧ r1.2.1 = false) ∨
      (r0.2.2.1 = true ∧ r1.2.2.1 = false) ∨ (r0.2.2.2 = true ∧ r1.2.2.2 = false)) ∨
      ((r1.1 = true ∧ r0.1 = false) ∨ (r1.2.1 = true ∧ r0.2.1 = false) ∨
      (r1.2.2.1 = true ∧ r0.2.2.1 = false) ∨ (r1.2.2.2 = true ∧ r0.2.2.2 = false)) := by
    clear flip_only half_of_flip h0 h1 b0 b1
    revert r0 r1 hne; decide
  rcases hdiff with hl | hr
  · exact half_of_flip r0 r1 h1 b0 b1 (flip_only r0 r1 hl)
  · have := half_of_flip r1 r0 h0 b1 b0 (flip_only r1 r0 hr)
    convert this using 2; ext y; simp [and_comm]

private lemma card_dot4_pair (r0 r1 : Vec4) (v : Vec2) :
    (Finset.univ.filter fun y : Vec4 => (dot4 r0 y, dot4 r1 y) = v).card = fiber4 r0 r1 v := by
  have hz : ∀ y : Vec4, dot4 (false, false, false, false) y = false := fun _ => rfl
  rcases v with ⟨v0, v1⟩; dsimp only [fiber4]
  simp only [Prod.mk.injEq]
  by_cases h0 : r0 = (false, false, false, false)
  · subst h0; by_cases h1 : r1 = (false, false, false, false)
    · subst h1; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hz]
      cases v0 <;> cases v1 <;> decide
    · simp only [beq_self_eq_true, beq_eq_false_iff_ne.mpr h1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hz]
      cases v0
      · simp only [true_and, beq_self_eq_true, ↓reduceIte]; exact card_dot4_eq r1 h1 v1
      · simp only [Bool.false_eq_true, false_and, Finset.filter_false, Finset.card_empty]; rfl
  · by_cases h1 : r1 = (false, false, false, false)
    · subst h1
      simp only [beq_eq_false_iff_ne.mpr h0, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hz]
      cases v1
      · simp only [and_true, beq_self_eq_true, ↓reduceIte]; exact card_dot4_eq r0 h0 v0
      · simp only [Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty]; rfl
    · by_cases heq : r0 = r1
      · subst heq
        simp only [beq_eq_false_iff_ne.mpr h0, Bool.and_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        by_cases hv : v0 = v1
        · subst hv; simp only [and_self, beq_self_eq_true, ↓reduceIte]; exact card_dot4_eq r0 h0 v0
        · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ ⟨ha, hb⟩; exact hv (ha.symm.trans hb)
      · simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr heq,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact card_dot4_pair_indep r0 r1 h0 h1 heq v0 v1

-- Fiber formula for Vec3 -> Vec2 and Vec3 -> Vec3 via 8-element tally (tiny!)
private def fiber32 (r0 r1 : Vec3) (v : Vec2) : ℕ :=
  let z : Vec3 := (false, false, false)
  if r0 == z && r1 == z then (if v == (false, false) then 8 else 0)
  else if r1 == z then (if v.2 == false then 4 else 0)
  else if r0 == z then (if v.1 == false then 4 else 0)
  else if r0 == r1 then (if v.1 == v.2 then 4 else 0)
  else 2

private lemma card_dot3_pair (r0 r1 : Vec3) (v : Vec2) :
    (Finset.univ.filter fun y : Vec3 => (dot3 r0 y, dot3 r1 y) = v).card = fiber32 r0 r1 v := by
  revert r0 r1 v; decide

-- For Vec3 -> Vec3 (only 8x8x8 = 512 triples of Vec3, or O(1) rank check!)
private def fiber33 (r0 r1 r2 : Vec3) (v : Vec3) : ℕ :=
  let z : Vec3 := (false, false, false)
  let x3 (a b : Vec3) : Vec3 := (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)
  if r0 == z then
    if v.1 == false then fiber32 r1 r2 (v.2.1, v.2.2) else 0
  else if r1 == z then
    if v.2.1 == false then fiber32 r0 r2 (v.1, v.2.2) else 0
  else if r1 == r0 then
    if v.1 == v.2.1 then fiber32 r0 r2 (v.1, v.2.2) else 0
  else if r2 == z then
    if v.2.2 == false then 2 else 0
  else if r2 == r0 then
    if v.2.2 == v.1 then 2 else 0
  else if r2 == r1 then
    if v.2.2 == v.2.1 then 2 else 0
  else if r2 == x3 r0 r1 then
    if v.2.2 == xor v.1 v.2.1 then 2 else 0
  else 1

private lemma card_dot3_triple (r0 r1 r2 : Vec3) (v : Vec3) :
    (Finset.univ.filter fun y : Vec3 => (dot3 r0 y, dot3 r1 y, dot3 r2 y) = v).card = fiber33 r0 r1 r2 v := by
  have hxr : ∀ a b y : Vec3, dot3 (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2) y = xor (dot3 a y) (dot3 b y) := by
    rintro ⟨a0,a1,a2⟩ ⟨b0,b1,b2⟩ ⟨y0,y1,y2⟩
    simp only [dot3, Bool.and_xor_distrib_right, xor_interchange]
  have hz : ∀ y : Vec3, dot3 (false, false, false) y = false := fun _ => rfl
  have hcard_indep : ∀ u0 u1 u2 : Vec3, u0 ≠ (false,false,false) → u1 ≠ (false,false,false) →
      u1 ≠ u0 → u2 ≠ (false,false,false) → u2 ≠ u0 → u2 ≠ u1 →
      u2 ≠ (xor u0.1 u1.1, xor u0.2.1 u1.2.1, xor u0.2.2 u1.2.2) →
      ∀ w : Vec3, (Finset.univ.filter fun y : Vec3 => (dot3 u0 y, dot3 u1 y, dot3 u2 y) = w).card = 1 := by
    intro u0 u1 u2 h0 h1 h10 h2 h20 h21 h201 w
    let f : Vec3 → Vec3 := fun y => (dot3 u0 y, dot3 u1 y, dot3 u2 y)
    -- f is injective: actually prove surjective/injective via kernel = 0!
    -- Even easier: f is determined by matrix [u0; u1; u2], its dual map (c0,c1,c2) ↦ c0 u0 ⊕ c1 u1 ⊕ c2 u2 is injective!
    let g : Vec3 → Vec3 := fun c =>
      (xor (c.1 && u0.1) (xor (c.2.1 && u1.1) (c.2.2 && u2.1)),
       xor (c.1 && u0.2.1) (xor (c.2.1 && u1.2.1) (c.2.2 && u2.2.1)),
       xor (c.1 && u0.2.2) (xor (c.2.1 && u1.2.2) (c.2.2 && u2.2.2)))
    have hginj : Function.Injective g := by
      have hgadd : ∀ a b : Vec3, g (XorGrp.xadd a b) = XorGrp.xadd (g a) (g b) := fun a b => by
        simp only [g, XorGrp.xadd, Bool.and_xor_distrib_right, xor_interchange]
      intro a b hab
      have h0' : g (XorGrp.xadd a b) = (false, false, false) := by
        rw [hgadd, hab]; exact XorGrp.xadd_self _
      have hc0 : XorGrp.xadd a b = (false, false, false) := by
        rcases hq : XorGrp.xadd a b with ⟨c0, c1, c2⟩
        rw [hq] at h0'
        have hxeq : ∀ a b : Bool, xor a b = false → a = b := by decide
        have hxeq3 : ∀ a b c : Bool, xor a (xor b c) = false → c = xor a b := by decide
        cases c0 <;> cases c1 <;> cases c2 <;>
          simp only [g, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false, Prod.mk.injEq] at h0'
        · rfl
        · exact absurd (Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)) h2
        · exact absurd (Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)) h1
        · exact absurd (Prod.ext (hxeq _ _ h0'.1).symm (Prod.ext (hxeq _ _ h0'.2.1).symm (hxeq _ _ h0'.2.2).symm)) h21
        · exact absurd (Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)) h0
        · exact absurd (Prod.ext (hxeq _ _ h0'.1).symm (Prod.ext (hxeq _ _ h0'.2.1).symm (hxeq _ _ h0'.2.2).symm)) h20
        · exact absurd (Prod.ext (hxeq _ _ h0'.1).symm (Prod.ext (hxeq _ _ h0'.2.1).symm (hxeq _ _ h0'.2.2).symm)) h10
        · exact absurd (Prod.ext (hxeq3 _ _ _ h0'.1) (Prod.ext (hxeq3 _ _ _ h0'.2.1) (hxeq3 _ _ _ h0'.2.2))) h201
      exact xadd_eq_zero_iff.mp hc0
    have hgsurj : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩ |>.2
    have hdot_adj : ∀ c y : Vec3, dot3 (g c) y = dot3 c (f y) := by
      rintro ⟨c0,c1,c2⟩ ⟨y0,y1,y2⟩
      simp only [dot3, g, f, Bool.and_xor_distrib_right, Bool.and_xor_distrib_left]
      simp only [Bool.and_assoc, xor_interchange]
    have hfinj : Function.Injective f := by
      intro y₁ y₂ hf
      have hall : ∀ e : Vec3, dot3 e y₁ = dot3 e y₂ := fun e => by
        obtain ⟨c, rfl⟩ := hgsurj e; rw [hdot_adj, hdot_adj, hf]
      have h1' := hall (true, false, false)
      have h2' := hall (false, true, false)
      have h3' := hall (false, false, true)
      simp [dot3] at h1' h2' h3'
      exact Prod.ext h1' (Prod.ext h2' h3')
    obtain ⟨y0, hy0⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩).2 w
    have hsing : (Finset.univ.filter fun y : Vec3 => f y = w) = {y0} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hfinj (h.trans hy0.symm), fun h => h ▸ hy0⟩
    rw [hsing, Finset.card_singleton]
  rcases v with ⟨v0, v1, v2⟩
  dsimp only [fiber33]
  simp only [Prod.mk.injEq]
  by_cases h0 : r0 = (false, false, false)
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, hz]
    cases v0
    · simp only [true_and, beq_self_eq_true, ↓reduceIte]
      simpa only [Prod.mk.injEq] using card_dot3_pair r1 r2 (v1, v2)
    · simp only [Bool.false_eq_true, false_and, Finset.filter_false, Finset.card_empty]; rfl
  · by_cases h1 : r1 = (false, false, false)
    · subst h1; simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hz]
      cases v1
      · simp only [true_and, beq_self_eq_true, ↓reduceIte]
        simpa only [Prod.mk.injEq] using card_dot3_pair r0 r2 (v0, v2)
      · simp only [Bool.false_eq_true, false_and, and_false, Finset.filter_false, Finset.card_empty]; rfl
    · by_cases h10 : r1 = r0
      · subst h10; simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        by_cases hv : v0 = v1
        · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
          rw [← card_dot3_pair r1 r2 (v0, v2)]; congr 1; ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, a, c⟩⟩
        · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ ⟨ha, hb, _⟩; exact hv (ha.symm.trans hb)
      · have hpair : ∀ w0 w1 : Bool, (Finset.univ.filter fun y : Vec3 => dot3 r0 y = w0 ∧ dot3 r1 y = w1).card = 2 := by
          intro w0 w1; have := card_dot3_pair r0 r1 (w0, w1)
          simp only [Prod.mk.injEq, fiber32, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
            beq_eq_false_iff_ne.mpr (Ne.symm h10), Bool.false_and, Bool.false_eq_true, ↓reduceIte] at this
          exact this
        by_cases h2 : r2 = (false, false, false)
        · subst h2
          simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hz]
          cases v2
          · simp only [and_true, beq_self_eq_true, ↓reduceIte]; exact hpair v0 v1
          · simp only [Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty]; rfl
        · by_cases h20 : r2 = r0
          · subst h20
            simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            by_cases hv : v2 = v0
            · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
              rw [← hpair v2 v1]; congr 1; ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, a⟩⟩
            · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro y _ ⟨ha, _, hc⟩; exact hv (hc.symm.trans ha)
          · by_cases h21 : r2 = r1
            · subst h21
              simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
                Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              by_cases hv : v2 = v1
              · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hpair v0 v2]; congr 1; ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b⟩⟩
              · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro y _ ⟨_, hb, hc⟩; exact hv (hc.symm.trans hb)
            · by_cases h201 : r2 = (xor r0.1 r1.1, xor r0.2.1 r1.2.1, xor r0.2.2 r1.2.2)
              · subst h201
                simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
                  beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h20, beq_eq_false_iff_ne.mpr h21,
                  Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hxr]
                by_cases hv : v2 = xor v0 v1
                · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
                  rw [← hpair v0 v1]; congr 1; ext y
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, by rw [a, b]⟩⟩
                · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro y _ ⟨ha, hb, hc⟩; exact hv (by rw [← hc, ha, hb])
              · simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
                  beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h20, beq_eq_false_iff_ne.mpr h21,
                  beq_eq_false_iff_ne.mpr h201, Bool.false_eq_true, ↓reduceIte]
                simpa only [Prod.mk.injEq] using hcard_indep r0 r1 r2 h0 h1 h10 h2 h20 h21 h201 (v0, v1, v2)

private def fastKey32 (m0 m1 : Mat3) : ℕ :=
  let cX (x : Vec3) := fiber32 (altRow3 m0 x) (altRow3 m1 x) (false, false)
  let isSq0 (x : Vec3) := (evalMat3 m0 x x == false) && (evalMat3 m1 x x == false)
  let nZ := 4 * allVec3.countP (fun x => cX x == 8)
  let nInv := 4 * allVec3.countP isSq0
  let cc := 4 * (allVec3.map fun x => if isSq0 x then (4 * cX x) ^ 3 else 0).sum
  let sqX (v : Vec2) := allVec3.countP fun x => (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2)
  let wX (v : Vec2) := (allVec3.map fun x => fiber32 (altRow3 m0 x) (altRow3 m1 x) v).sum
  let sw := (allVec2NZ.map fun v => fPair (4 * sqX v) (16 * wX v)).sum
  packKey nZ nInv cc sw

private def fastKey33 (m0 m1 m2 : Mat3) : ℕ :=
  let cX (x : Vec3) := fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) (false, false, false)
  let isSq0 (x : Vec3) := (evalMat3 m0 x x == false) && (evalMat3 m1 x x == false) && (evalMat3 m2 x x == false)
  let nZ := 8 * allVec3.countP (fun x => cX x == 8)
  let nInv := 8 * allVec3.countP isSq0
  let cc := 8 * (allVec3.map fun x => if isSq0 x then (8 * cX x) ^ 3 else 0).sum
  let sqX (v : Vec3) := allVec3.countP fun x =>
    (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2.1) && (evalMat3 m2 x x == v.2.2)
  let wX (v : Vec3) := (allVec3.map fun x => fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) v).sum
  let sw := (allVec3NZ.map fun v => fPair (8 * sqX v) (64 * wX v)).sum
  packKey nZ nInv cc sw

private def fastKey42 (m0 m1 : Mat4) : ℕ :=
  let cX (x : Vec4) := fiber4 (altRow4 m0 x) (altRow4 m1 x) (false, false)
  let isSq0 (x : Vec4) := (evalMat4 m0 x x == false) && (evalMat4 m1 x x == false)
  let nZ := 4 * allVec4.countP (fun x => cX x == 16)
  let nInv := 4 * allVec4.countP isSq0
  let cc := 4 * (allVec4.map fun x => if isSq0 x then (4 * cX x) ^ 3 else 0).sum
  let sqX (v : Vec2) := allVec4.countP fun x => (evalMat4 m0 x x == v.1) && (evalMat4 m1 x x == v.2)
  let wX (v : Vec2) := (allVec4.map fun x => fiber4 (altRow4 m0 x) (altRow4 m1 x) v).sum
  let sw := (allVec2NZ.map fun v => fPair (4 * sqX v) (16 * wX v)).sum
  packKey nZ nInv cc sw

private lemma finset_card_prod_filter {α : Type} [Fintype α] [DecidableEq α]
    (p : α → α → Prop) [DecidablePred (fun q : α × α => p q.1 q.2)] [∀ x, DecidablePred (p x)] :
    (Finset.univ.filter fun q : α × α => p q.1 q.2).card =
    ∑ x : α, (Finset.univ.filter fun y : α => p x y).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm

private lemma packKey_congr {a1 a2 b1 b2 c1 c2 d1 d2 : ℕ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) :
    packKey a1 b1 c1 d1 = packKey a2 b2 c2 d2 := by
  subst ha hb hc hd; rfl

private lemma grpKey_bi32 (m0 m1 : Mat3) : grpKey (C2G (bi32 m0 m1)) = fastKey32 m0 m1 := by
  rw [C2G.grpKey_eq]
  have hY : Fintype.card Vec2 = 4 := by decide
  have hX : Fintype.card Vec3 = 8 := by decide
  have halt : ∀ x y : Vec3, (bi32 m0 m1).alt x y = (dot3 (altRow3 m0 x) y, dot3 (altRow3 m1 x) y) :=
    fun x y => Prod.ext (xor_evalMat3_eq_dot3 m0 x y) (xor_evalMat3_eq_dot3 m1 x y)
  have hcX : ∀ x : Vec3, (Finset.univ.filter fun x' : Vec3 => (bi32 m0 m1).alt x x' = XorGrp.zero).card =
      fiber32 (altRow3 m0 x) (altRow3 m1 x) (false, false) := fun x => by
    simp_rw [halt]; exact card_dot3_pair _ _ (false, false)
  have hsqX : ∀ v : Vec2, (Finset.univ.filter fun x : Vec3 => (bi32 m0 m1).toFun x x = v).card =
      allVec3.countP fun x => (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2) := fun v => by
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi32, Prod.ext_iff,
      Bool.and_eq_true, beq_iff_eq]
  have hwX : ∀ v : Vec2, (Finset.univ.filter fun p : Vec3 × Vec3 => (bi32 m0 m1).alt p.1 p.2 = v).card =
      (allVec3.map fun x => fiber32 (altRow3 m0 x) (altRow3 m1 x) v).sum := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type, list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; simp_rw [halt]; exact card_dot3_pair _ _ v
  dsimp only [fastKey32]
  apply packKey_congr
  · rw [hY, hX]; congr 1
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX, beq_iff_eq]
  · rw [hY]; exact congrArg (4 * ·) (hsqX (false, false))
  · rw [hY]; congr 1
    rw [list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcX x]; simp only [bi32, XorGrp.zero, Prod.ext_iff, Bool.and_eq_true, beq_iff_eq]
  · rw [hY, list_sum_eq_finset_sum _ nodup_allVec2NZ, toFinset_allVec2NZ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsqX v, hwX v]

private lemma grpKey_bi33 (m0 m1 m2 : Mat3) : grpKey (C2G (bi33 m0 m1 m2)) = fastKey33 m0 m1 m2 := by
  rw [C2G.grpKey_eq]
  have hX : Fintype.card Vec3 = 8 := by decide
  have halt : ∀ x y : Vec3, (bi33 m0 m1 m2).alt x y =
      (dot3 (altRow3 m0 x) y, dot3 (altRow3 m1 x) y, dot3 (altRow3 m2 x) y) := fun x y =>
    Prod.ext (xor_evalMat3_eq_dot3 m0 x y) (Prod.ext (xor_evalMat3_eq_dot3 m1 x y) (xor_evalMat3_eq_dot3 m2 x y))
  have hcX : ∀ x : Vec3, (Finset.univ.filter fun x' : Vec3 => (bi33 m0 m1 m2).alt x x' = XorGrp.zero).card =
      fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) (false, false, false) := fun x => by
    simp_rw [halt]; exact card_dot3_triple _ _ _ (false, false, false)
  have hsqX : ∀ v : Vec3, (Finset.univ.filter fun x : Vec3 => (bi33 m0 m1 m2).toFun x x = v).card =
      allVec3.countP fun x =>
        (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2.1) && (evalMat3 m2 x x == v.2.2) := fun v => by
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi33, Prod.ext_iff,
      Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hwX : ∀ v : Vec3, (Finset.univ.filter fun p : Vec3 × Vec3 => (bi33 m0 m1 m2).alt p.1 p.2 = v).card =
      (allVec3.map fun x => fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) v).sum := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type, list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; simp_rw [halt]; exact card_dot3_triple _ _ _ v
  dsimp only [fastKey33]
  apply packKey_congr
  · rw [hX]; congr 1
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX, beq_iff_eq]
  · rw [hX]; congr 1; exact hsqX (false, false, false)
  · rw [hX]; congr 1
    rw [list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcX x]; simp only [bi33, XorGrp.zero, Prod.ext_iff, Bool.and_eq_true, beq_iff_eq, and_assoc]
  · rw [hX, list_sum_eq_finset_sum _ nodup_allVec3NZ, toFinset_allVec3NZ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsqX v, hwX v]

private lemma grpKey_bi42 (m0 m1 : Mat4) : grpKey (C2G (bi42 m0 m1)) = fastKey42 m0 m1 := by
  rw [C2G.grpKey_eq]
  have hY : Fintype.card Vec2 = 4 := by decide
  have hX : Fintype.card Vec4 = 16 := by decide
  have halt : ∀ x y : Vec4, (bi42 m0 m1).alt x y = (dot4 (altRow4 m0 x) y, dot4 (altRow4 m1 x) y) :=
    fun x y => Prod.ext (xor_evalMat4_eq_dot4 m0 x y) (xor_evalMat4_eq_dot4 m1 x y)
  have hcX : ∀ x : Vec4, (Finset.univ.filter fun x' : Vec4 => (bi42 m0 m1).alt x x' = XorGrp.zero).card =
      fiber4 (altRow4 m0 x) (altRow4 m1 x) (false, false) := fun x => by
    simp_rw [halt]; exact card_dot4_pair _ _ (false, false)
  have hsqX : ∀ v : Vec2, (Finset.univ.filter fun x : Vec4 => (bi42 m0 m1).toFun x x = v).card =
      allVec4.countP fun x => (evalMat4 m0 x x == v.1) && (evalMat4 m1 x x == v.2) := fun v => by
    rw [list_countP_eq_filter_card _ nodup_allVec4, toFinset_allVec4]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi42, Prod.ext_iff,
      Bool.and_eq_true, beq_iff_eq]
  have hwX : ∀ v : Vec2, (Finset.univ.filter fun p : Vec4 × Vec4 => (bi42 m0 m1).alt p.1 p.2 = v).card =
      (allVec4.map fun x => fiber4 (altRow4 m0 x) (altRow4 m1 x) v).sum := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type, list_sum_eq_finset_sum _ nodup_allVec4, toFinset_allVec4]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; simp_rw [halt]; exact card_dot4_pair _ _ v
  dsimp only [fastKey42]
  apply packKey_congr
  · rw [hY, hX]; apply congrArg (4 * ·)
    rw [list_countP_eq_filter_card _ nodup_allVec4, toFinset_allVec4]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX, beq_iff_eq]
  · rw [hY]; congr 1; exact hsqX (false, false)
  · rw [hY]; apply congrArg (4 * ·)
    rw [list_sum_eq_finset_sum _ nodup_allVec4, toFinset_allVec4, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcX x]; simp only [bi42, XorGrp.zero, Prod.ext_iff, Bool.and_eq_true, beq_iff_eq]
  · rw [hY, list_sum_eq_finset_sum _ nodup_allVec2NZ, toFinset_allVec2NZ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsqX v, hwX v]

/-! ### Disjoint union helper & witness tables (orders 32 and 64) -/

private lemma add_le_g_of_exp4_split {α β : Type*} (n : ℕ)
    (l1 : List α) (g1 : α → FiniteGrp.{0})
    (hc1 : ∀ a ∈ l1, Nat.card (g1 a) = n)
    (hexp1 : ∀ a ∈ l1, ∀ x : g1 a, x ^ 4 = 1)
    (hf1 : (l1.map (fun a => grpKey (g1 a))).Nodup)
    (l2 : List β) (g2 : β → FiniteGrp.{0})
    (hc2 : ∀ b ∈ l2, Nat.card (g2 b) = n)
    (hexp2 : ∀ b ∈ l2, powCard (g2 b) 4 < n)
    (hkey2 : ∃ f : FiniteGrp.{0} → ℕ,
      (∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → f G = f H) ∧
      (l2.map (fun b => f (g2 b))).Nodup) :
    l1.length + l2.length ≤ g n := by
  classical
  rcases hkey2 with ⟨f2, hf2inv, hf2nodup⟩
  let q1 := (l1.map (fun a => Quotient.mk grpSetoid (g1 a))).toFinset
  let q2 := (l2.map (fun b => Quotient.mk grpSetoid (g2 b))).toFinset
  have hnd1 : (l1.map (fun a => Quotient.mk grpSetoid (g1 a))).Nodup := by
    refine List.Nodup.of_map
      (Quotient.lift (fun G : FiniteGrp.{0} => grpKey G)
        (fun G H h => grpKey_congr (Classical.choice (mulEquiv_of_iso (Classical.choice h))))) ?_
    rw [List.map_map]; exact hf1
  have hnd2 : (l2.map (fun b => Quotient.mk grpSetoid (g2 b))).Nodup := by
    refine List.Nodup.of_map
      (Quotient.lift f2 (fun G H h => hf2inv G H (mulEquiv_of_iso (Classical.choice h)))) ?_
    rw [List.map_map]; exact hf2nodup
  have hdisj : Disjoint q1 q2 := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [q1, q2, List.mem_toFinset, List.mem_map] at hq1 hq2
    rcases hq1 with ⟨a, ha, rfl⟩; rcases hq2 with ⟨b, hb, heq⟩
    obtain ⟨e⟩ := mulEquiv_of_iso (Classical.choice (Quotient.exact heq))
    have hpc := powCard_congr e 4
    have h1 : powCard (g1 a) 4 = n := by
      let _ := Fintype.ofFinite (g1 a); let _ := Classical.decEq (g1 a)
      rw [powCard_eq_fintype]
      have : (Finset.univ.filter fun x : g1 a => x ^ 4 = 1) = Finset.univ := by
        ext x; simp [hexp1 a ha x]
      rw [this, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1 a ha]
    have h2 := hexp2 b hb; omega
  have hsub : ((q1 ∪ q2 : Finset (Quotient grpSetoid)) : Set (Quotient grpSetoid)) ⊆
      Quotient.mk grpSetoid '' {G : FiniteGrp.{0} | Nat.card G = n} := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_union, q1, q2, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨g1 a, hc1 a ha, rfl⟩
    · exact ⟨g2 b, hc2 b hb, rfl⟩
  calc l1.length + l2.length
      = q1.card + q2.card := by
        dsimp only [q1, q2]
        rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
          List.length_map, List.length_map]
    _ = (q1 ∪ q2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((q1 ∪ q2 : Finset (Quotient grpSetoid)) : Set (Quotient grpSetoid)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ g n := Set.ncard_le_ncard hsub (classes_finite n)

private def w32_0 : Mat3 × Mat3 := ((Mat3.mk true true false true false false), (Mat3.mk false true true false false true))
private def w32_1 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk true false true true true true))
private def w32_2 : Mat3 × Mat3 := ((Mat3.mk false false true true false false), (Mat3.mk true true false false true false))
private def w32_3 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk true false true false false true))
private def w32_4 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk true false true false true true))
private def w32_5 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true true false false))
private def w32_6 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true false true false))
private def w32_7 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true false true true))
private def w32_8 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true false false false))
private def w32_9 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false false true true true))
private def w32_10 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false true true false false))
private def w32_11 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk true true false true false false))
private def w32_12 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false true false true false false))
private def w32_13 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false false false true false))
private def w32_14 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk false false true true false false))
private def w32_15 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false true false false false false))
private def w32_16 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk false true false false false false))
private def w32_17 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false false true false false))
private def w32_18 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk true false false false false false))
private def w32_19 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk false false false false false false))
private lemma wk32_0 : fastKey32 w32_0.1 w32_0.2 = 80801310721422810281 := rfl
private lemma wk32_1 : fastKey32 w32_1.1 w32_1.2 = 80801310721965210060 := rfl
private lemma wk32_2 : fastKey32 w32_2.1 w32_2.2 = 81601331200830451081 := rfl
private lemma wk32_3 : fastKey32 w32_3.1 w32_3.2 = 81601474560364244656 := rfl
private lemma wk32_4 : fastKey32 w32_4.1 w32_4.2 = 82401351682138437078 := rfl
private lemma wk32_5 : fastKey32 w32_5.1 w32_5.2 = 82401495042138437078 := rfl
private lemma wk32_6 : fastKey32 w32_6.1 w32_6.2 = 83201515520560823111 := rfl
private lemma wk32_7 : fastKey32 w32_7.1 w32_7.2 = 84001392642854063875 := rfl
private lemma wk32_8 : fastKey32 w32_8.1 w32_8.2 = 84001822722854063875 := rfl
private lemma wk32_9 : fastKey32 w32_9.1 w32_9.2 = 160801310721778883182 := rfl
private lemma wk32_10 : fastKey32 w32_10.1 w32_10.2 = 161601474561451784253 := rfl
private lemma wk32_11 : fastKey32 w32_11.1 w32_11.2 = 161602621440453412469 := rfl
private lemma wk32_12 : fastKey32 w32_12.1 w32_12.2 = 161602621440958719861 := rfl
private lemma wk32_13 : fastKey32 w32_13.1 w32_13.2 = 162401638401518316019 := rfl
private lemma wk32_14 : fastKey32 w32_14.1 w32_14.2 = 163201802240082504046 := rfl
private lemma wk32_15 : fastKey32 w32_15.1 w32_15.2 = 163202949121219391313 := rfl
private lemma wk32_16 : fastKey32 w32_16.1 w32_16.2 = 164803276800289459565 := rfl
private lemma wk32_17 : fastKey32 w32_17.1 w32_17.2 = 641602621441743487032 := rfl
private lemma wk32_18 : fastKey32 w32_18.1 w32_18.2 = 643205242880669260296 := rfl
private lemma wk32_19 : fastKey32 w32_19.1 w32_19.2 = 646410485760000000000 := rfl
private def wits32 : List (Mat3 × Mat3) := [w32_0, w32_1, w32_2, w32_3, w32_4, w32_5, w32_6, w32_7, w32_8, w32_9, w32_10, w32_11, w32_12, w32_13, w32_14, w32_15, w32_16, w32_17, w32_18, w32_19]

private lemma wits32_strict : isStrictInc (wits32.map fun p => fastKey32 p.1 p.2) = true := by
  have hm : (wits32.map fun p => fastKey32 p.1 p.2) = [80801310721422810281, 80801310721965210060, 81601331200830451081, 81601474560364244656, 82401351682138437078, 82401495042138437078, 83201515520560823111, 84001392642854063875, 84001822722854063875, 160801310721778883182, 161601474561451784253, 161602621440453412469, 161602621440958719861, 162401638401518316019, 163201802240082504046, 163202949121219391313, 164803276800289459565, 641602621441743487032, 643205242880669260296, 646410485760000000000] := by
    simp only [wits32, List.map_cons, List.map_nil, wk32_0, wk32_1, wk32_2, wk32_3, wk32_4, wk32_5, wk32_6, wk32_7, wk32_8, wk32_9, wk32_10, wk32_11, wk32_12, wk32_13, wk32_14, wk32_15, wk32_16, wk32_17, wk32_18, wk32_19]
  rw [hm]; rfl

private lemma g_32_ge_24 : 24 ≤ g 32 := by
  let ab32 : List FiniteGrp.{0} := [
    FiniteGrp.of (Multiplicative (ZMod 32)),
    FiniteGrp.of (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
  ]
  have h := add_le_g_of_exp4_split 32
    wits32 (fun p => FiniteGrp.of (C2G (bi32 p.1 p.2)))
    (fun p _ => by
      change Nat.card (C2G (bi32 p.1 p.2)) = 32
      rw [Nat.card_eq_fintype_card, C2G.card]; decide)
    (fun p _ x => C2G.pow_four_eq_one (bi32 p.1 p.2) x)
    (by
      have heq : (wits32.map fun p => grpKey (FiniteGrp.of (C2G (bi32 p.1 p.2)))) =
          wits32.map (fun p => fastKey32 p.1 p.2) :=
        List.map_congr_left fun p _ => grpKey_bi32 p.1 p.2
      rw [heq]; exact nodup_of_isStrictInc wits32_strict)
    ab32 id
    (fun G hG => by
      simp only [ab32, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl <;>
        simp only [id_eq, natCard_of, Fintype.card_prod, card_mult_zmod])
    (fun G hG => by
      simp only [ab32, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      · change powCard (Multiplicative (ZMod 32)) 4 < 32
        rw [powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 4 < 32
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 4 < 32
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4 < 32
        simp only [powCard_prod, powCard_mult_zmod]; decide)
    ⟨fun G => (powCard G 2 * 100 + powCard G 4) * 100 + powCard G 8,
     fun G H ⟨e⟩ => by dsimp only; rw [powCard_congr e 2, powCard_congr e 4, powCard_congr e 8],
     by
       change [
         (powCard (Multiplicative (ZMod 32)) 2 * 100 + powCard (Multiplicative (ZMod 32)) 4) * 100 + powCard (Multiplicative (ZMod 32)) 8,
         (powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 8,
         (powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 8,
         (powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 8
       ].Nodup
       simp only [powCard_prod, powCard_mult_zmod]; decide⟩
  exact le_trans (by decide) h

private inductive Wit64
  | m42 (m0 m1 : Mat4)
  | m33 (m0 m1 m2 : Mat3)

private def Wit64.toGrp : Wit64 → FiniteGrp.{0}
  | .m42 m0 m1 => FiniteGrp.of (C2G (bi42 m0 m1))
  | .m33 m0 m1 m2 => FiniteGrp.of (C2G (bi33 m0 m1 m2))

private def Wit64.fastKey : Wit64 → ℕ
  | .m42 m0 m1 => fastKey42 m0 m1
  | .m33 m0 m1 m2 => fastKey33 m0 m1 m2

private lemma Wit64.grpKey_eq (w : Wit64) : grpKey w.toGrp = w.fastKey := by
  cases w with
  | m42 m0 m1 => exact grpKey_bi42 m0 m1
  | m33 m0 m1 m2 => exact grpKey_bi33 m0 m1 m2

private lemma Wit64.card_eq (w : Wit64) : Nat.card w.toGrp = 64 := by
  cases w with
  | m42 m0 m1 => change Nat.card (C2G (bi42 m0 m1)) = 64; rw [Nat.card_eq_fintype_card, C2G.card]; decide
  | m33 m0 m1 m2 => change Nat.card (C2G (bi33 m0 m1 m2)) = 64; rw [Nat.card_eq_fintype_card, C2G.card]; decide

private lemma Wit64.pow_four (w : Wit64) (x : w.toGrp) : x ^ 4 = 1 := by
  cases w with
  | m42 m0 m1 => exact C2G.pow_four_eq_one (bi42 m0 m1) x
  | m33 m0 m1 m2 => exact C2G.pow_four_eq_one (bi33 m0 m1 m2) x

private def w64_0 : Wit64 := Wit64.m42 (Mat4.mk true false true true true false true false true true) (Mat4.mk true false true true false true true true true true)
private def w64_1 : Wit64 := Wit64.m42 (Mat4.mk true true false false true false false false false false) (Mat4.mk true true true false true false true true true true)
private def w64_2 : Wit64 := Wit64.m42 (Mat4.mk true true true false true false false true true false) (Mat4.mk true false false true false true true false false true)
private def w64_3 : Wit64 := Wit64.m42 (Mat4.mk false true true false true true true true false true) (Mat4.mk true false true false false false true true false false)
private def w64_4 : Wit64 := Wit64.m42 (Mat4.mk false false false true true true true true false false) (Mat4.mk true true false true true true true true true true)
private def w64_5 : Wit64 := Wit64.m42 (Mat4.mk true false false false true false false true false true) (Mat4.mk true true false false true true false false true false)
private def w64_6 : Wit64 := Wit64.m42 (Mat4.mk true false false true false true true false false false) (Mat4.mk false true true false false false true true false true)
private def w64_7 : Wit64 := Wit64.m42 (Mat4.mk true false false false false false true true true true) (Mat4.mk false true false false false false false false false true)
private def w64_8 : Wit64 := Wit64.m42 (Mat4.mk false true false false true false true true false false) (Mat4.mk true false false true false false true true true false)
private def w64_9 : Wit64 := Wit64.m42 (Mat4.mk true false false true true true false true false true) (Mat4.mk true true true false true true false true false false)
private def w64_10 : Wit64 := Wit64.m42 (Mat4.mk true false false true true true false true false false) (Mat4.mk false false false false true true false false true true)
private def w64_11 : Wit64 := Wit64.m42 (Mat4.mk false false true true true false true false true true) (Mat4.mk true false true false true false true true true true)
private def w64_12 : Wit64 := Wit64.m42 (Mat4.mk false true true false true false true false false true) (Mat4.mk true false true true false false true false false true)
private def w64_13 : Wit64 := Wit64.m42 (Mat4.mk true true true false true true false false true false) (Mat4.mk true false false true true true false false true false)
private def w64_14 : Wit64 := Wit64.m42 (Mat4.mk true true false true true true false true true true) (Mat4.mk true false true true true false true false true false)
private def w64_15 : Wit64 := Wit64.m42 (Mat4.mk false true false true true true true false false true) (Mat4.mk true true false true true true true true false false)
private def w64_16 : Wit64 := Wit64.m42 (Mat4.mk false true false true false true true true true true) (Mat4.mk true false false false false true true true false true)
private def w64_17 : Wit64 := Wit64.m42 (Mat4.mk false true false true false true false true false false) (Mat4.mk true true true false true false false true true false)
private def w64_18 : Wit64 := Wit64.m42 (Mat4.mk true true true false false false false true true true) (Mat4.mk true true false true false true true true true false)
private def w64_19 : Wit64 := Wit64.m42 (Mat4.mk false false true true true true true true true true) (Mat4.mk false true true true false true true true false false)
private def w64_20 : Wit64 := Wit64.m42 (Mat4.mk false false true true true false false false false false) (Mat4.mk false false true true true true false true false false)
private def w64_21 : Wit64 := Wit64.m42 (Mat4.mk false true false false true true false false true false) (Mat4.mk false true false true false true false true true true)
private def w64_22 : Wit64 := Wit64.m42 (Mat4.mk true true false true false true false true true true) (Mat4.mk true false true true true false true true true false)
private def w64_23 : Wit64 := Wit64.m42 (Mat4.mk false true false false false true true true false false) (Mat4.mk false false true true false false true false false true)
private def w64_24 : Wit64 := Wit64.m42 (Mat4.mk false false true true false true false true true true) (Mat4.mk true false false true false true false true true true)
private def w64_25 : Wit64 := Wit64.m42 (Mat4.mk true true false true false true false false false true) (Mat4.mk false false false false false false false false false false)
private def w64_26 : Wit64 := Wit64.m42 (Mat4.mk false true false false true false false true true false) (Mat4.mk false true false false false false false false true true)
private def w64_27 : Wit64 := Wit64.m42 (Mat4.mk false true true true false false false true true false) (Mat4.mk false true false true false false true false true true)
private def w64_28 : Wit64 := Wit64.m42 (Mat4.mk false false false false false false false false true false) (Mat4.mk true true true false true true true false true false)
private def w64_29 : Wit64 := Wit64.m42 (Mat4.mk false false false true false true false true true true) (Mat4.mk false false false false false true false false true false)
private def w64_30 : Wit64 := Wit64.m42 (Mat4.mk false true true false true true true false false false) (Mat4.mk false true true true true true true false true true)
private def w64_31 : Wit64 := Wit64.m42 (Mat4.mk false true false false true false true false true true) (Mat4.mk false true false false true false false false true true)
private def w64_32 : Wit64 := Wit64.m42 (Mat4.mk false false false true true true true false false true) (Mat4.mk false true false false true true false false false false)
private def w64_33 : Wit64 := Wit64.m42 (Mat4.mk false true false true false false true true true true) (Mat4.mk false false false false false false false false false false)
private def w64_34 : Wit64 := Wit64.m42 (Mat4.mk true true true false true false false false false false) (Mat4.mk false false true true false true true true true true)
private def w64_35 : Wit64 := Wit64.m42 (Mat4.mk false true true true false false false true false false) (Mat4.mk true false false false true true false false true true)
private def w64_36 : Wit64 := Wit64.m33 (Mat3.mk false false true true false false) (Mat3.mk true false true false true false) (Mat3.mk true true true true false true)
private def w64_37 : Wit64 := Wit64.m33 (Mat3.mk false true true true false true) (Mat3.mk true true false false true false) (Mat3.mk false false false true true true)
private def w64_38 : Wit64 := Wit64.m33 (Mat3.mk true true true true false true) (Mat3.mk false true true true true false) (Mat3.mk false false true false true false)
private def w64_39 : Wit64 := Wit64.m42 (Mat4.mk true true true true true false false true false true) (Mat4.mk true true true true false true false false true false)
private def w64_40 : Wit64 := Wit64.m33 (Mat3.mk false true false false true false) (Mat3.mk true false false true false true) (Mat3.mk true true true true false true)
private def w64_41 : Wit64 := Wit64.m33 (Mat3.mk true true true false true false) (Mat3.mk false false false true false true) (Mat3.mk true false true true true true)
private def w64_42 : Wit64 := Wit64.m33 (Mat3.mk false true true false true false) (Mat3.mk true true false false false true) (Mat3.mk false false true true false true)
private def w64_43 : Wit64 := Wit64.m33 (Mat3.mk true false false true true true) (Mat3.mk false true false false true true) (Mat3.mk true true false false false false)
private def w64_44 : Wit64 := Wit64.m33 (Mat3.mk true true false true false true) (Mat3.mk true false false false true false) (Mat3.mk false false false false true false)
private def w64_45 : Wit64 := Wit64.m33 (Mat3.mk false false false true false true) (Mat3.mk true true false true true true) (Mat3.mk true true false false false true)
private def w64_46 : Wit64 := Wit64.m33 (Mat3.mk true false true false true false) (Mat3.mk false true false false true true) (Mat3.mk false false true true true true)
private def w64_47 : Wit64 := Wit64.m42 (Mat4.mk true true false false true true true true false false) (Mat4.mk false true true true false false false true false true)
private def w64_48 : Wit64 := Wit64.m42 (Mat4.mk false true true false false false true true true false) (Mat4.mk false false true false true true false false true false)
private def w64_49 : Wit64 := Wit64.m33 (Mat3.mk false true false true false false) (Mat3.mk false false false false true true) (Mat3.mk true false true false false false)
private def w64_50 : Wit64 := Wit64.m33 (Mat3.mk false false true true false true) (Mat3.mk true false true true true false) (Mat3.mk false true true false false false)
private def w64_51 : Wit64 := Wit64.m33 (Mat3.mk true true true true true false) (Mat3.mk true true true true false false) (Mat3.mk true true false true true true)
private def w64_52 : Wit64 := Wit64.m33 (Mat3.mk true true true false false true) (Mat3.mk false true false true false false) (Mat3.mk true false false false false true)
private def w64_53 : Wit64 := Wit64.m42 (Mat4.mk false false false false true true false true true true) (Mat4.mk false false false false false true true false true true)
private def w64_54 : Wit64 := Wit64.m33 (Mat3.mk false true true true false true) (Mat3.mk false false true false true true) (Mat3.mk true false false false false true)
private def w64_55 : Wit64 := Wit64.m33 (Mat3.mk false true true true false true) (Mat3.mk false false false false true false) (Mat3.mk false true true false true false)
private def w64_56 : Wit64 := Wit64.m33 (Mat3.mk true false false true false true) (Mat3.mk false false true true true false) (Mat3.mk true true true false false false)
private def w64_57 : Wit64 := Wit64.m42 (Mat4.mk true true true false false false true false true false) (Mat4.mk true false true false true false false false true false)
private def w64_58 : Wit64 := Wit64.m42 (Mat4.mk false false false true false false true true false true) (Mat4.mk false true false true true false true true false true)
private def w64_59 : Wit64 := Wit64.m33 (Mat3.mk true true false false true true) (Mat3.mk true false true false true true) (Mat3.mk false false true false false true)
private def w64_60 : Wit64 := Wit64.m42 (Mat4.mk true false false false true false true false true true) (Mat4.mk false true true true true true true false false true)
private def w64_61 : Wit64 := Wit64.m33 (Mat3.mk false false true true false false) (Mat3.mk true false true false false false) (Mat3.mk false false false true true false)
private def w64_62 : Wit64 := Wit64.m42 (Mat4.mk false true false false true false false false false false) (Mat4.mk true true false false false false true false false false)
private def w64_63 : Wit64 := Wit64.m33 (Mat3.mk false true false false false true) (Mat3.mk false true false false false false) (Mat3.mk false true true false false false)
private def w64_64 : Wit64 := Wit64.m33 (Mat3.mk false true false false true false) (Mat3.mk false false true false false true) (Mat3.mk false true false false false false)
private def w64_65 : Wit64 := Wit64.m42 (Mat4.mk true false true false false false false false false false) (Mat4.mk true false true false false true false true false false)
private def w64_66 : Wit64 := Wit64.m33 (Mat3.mk false false false true false true) (Mat3.mk false true true true true false) (Mat3.mk false true true true false true)
private def w64_67 : Wit64 := Wit64.m42 (Mat4.mk false false false true false false true false false false) (Mat4.mk false true true true false true false true true false)
private def w64_68 : Wit64 := Wit64.m42 (Mat4.mk false false false true false false true false false false) (Mat4.mk false false false false false false true false true true)
private def w64_69 : Wit64 := Wit64.m42 (Mat4.mk true false false false true false false true false true) (Mat4.mk true true true false true true true true true true)
private def w64_70 : Wit64 := Wit64.m33 (Mat3.mk true true true false false false) (Mat3.mk false false false true false false) (Mat3.mk true true true true false true)
private def w64_71 : Wit64 := Wit64.m33 (Mat3.mk true true true true false false) (Mat3.mk true false false false false false) (Mat3.mk true true true false false true)
private def w64_72 : Wit64 := Wit64.m42 (Mat4.mk false false false false false false false true false false) (Mat4.mk false false true true true false false false false false)
private def w64_73 : Wit64 := Wit64.m42 (Mat4.mk true true true true false true false false true true) (Mat4.mk true false false false true false false false false true)
private def w64_74 : Wit64 := Wit64.m33 (Mat3.mk true false false false false false) (Mat3.mk false true true false true false) (Mat3.mk false true true false true true)
private def w64_75 : Wit64 := Wit64.m42 (Mat4.mk true true false false true true true true false true) (Mat4.mk false false false false false false false false false false)
private def w64_76 : Wit64 := Wit64.m42 (Mat4.mk true true true false false false false false false false) (Mat4.mk false false false false true false false true false false)
private def w64_77 : Wit64 := Wit64.m33 (Mat3.mk false false false true false true) (Mat3.mk false true true true false true) (Mat3.mk true true true true false true)
private def w64_78 : Wit64 := Wit64.m42 (Mat4.mk false true false true false false false false false false) (Mat4.mk true false false false false false false true false true)
private def w64_79 : Wit64 := Wit64.m42 (Mat4.mk false false false false false false false false false false) (Mat4.mk false false true true true false false true true true)
private def w64_80 : Wit64 := Wit64.m42 (Mat4.mk false true true false true true true false true false) (Mat4.mk true true true false false true true false true true)
private def w64_81 : Wit64 := Wit64.m42 (Mat4.mk true true true true false false false false false false) (Mat4.mk false false false false false false false false false false)
private def w64_82 : Wit64 := Wit64.m33 (Mat3.mk true false false false false false) (Mat3.mk true false false true false false) (Mat3.mk true false false true false true)
private def w64_83 : Wit64 := Wit64.m42 (Mat4.mk true false false false true false false false false true) (Mat4.mk true false false false true false false true false false)
private def w64_84 : Wit64 := Wit64.m42 (Mat4.mk false false false false false false false false false false) (Mat4.mk false false false false true false false true false true)
private def w64_85 : Wit64 := Wit64.m42 (Mat4.mk false false false false false false false false false false) (Mat4.mk false false false false false false false false false false)
private lemma wk64_0 : Wit64.fastKey w64_0 = 80810485761287526381 := rfl
private lemma wk64_1 : Wit64.fastKey w64_1 = 80810485761722477961 := rfl
private lemma wk64_2 : Wit64.fastKey w64_2 = 80810485762659169988 := rfl
private lemma wk64_3 : Wit64.fastKey w64_3 = 81610649600095141645 := rfl
private lemma wk64_4 : Wit64.fastKey w64_4 = 81611796480523115330 := rfl
private lemma wk64_5 : Wit64.fastKey w64_5 = 81611796482199098653 := rfl
private lemma wk64_6 : Wit64.fastKey w64_6 = 82410813440841437302 := rfl
private lemma wk64_7 : Wit64.fastKey w64_7 = 82410813442513306195 := rfl
private lemma wk64_8 : Wit64.fastKey w64_8 = 82411960322513306195 := rfl
private lemma wk64_9 : Wit64.fastKey w64_9 = 82413107202021264844 := rfl
private lemma wk64_10 : Wit64.fastKey w64_10 = 82413107202181482322 := rfl
private lemma wk64_11 : Wit64.fastKey w64_11 = 83210977281546896086 := rfl
private lemma wk64_12 : Wit64.fastKey w64_12 = 83212124161546896086 := rfl
private lemma wk64_13 : Wit64.fastKey w64_13 = 83212124161787098535 := rfl
private lemma wk64_14 : Wit64.fastKey w64_14 = 83214417921047876840 := rfl
private lemma wk64_15 : Wit64.fastKey w64_15 = 83214417921345714739 := rfl
private lemma wk64_16 : Wit64.fastKey w64_16 = 84011141121650928940 := rfl
private lemma wk64_17 : Wit64.fastKey w64_17 = 84011141122339448213 := rfl
private lemma wk64_18 : Wit64.fastKey w64_18 = 84012288000669289759 := rfl
private lemma wk64_19 : Wit64.fastKey w64_19 = 84012288001650928940 := rfl
private lemma wk64_20 : Wit64.fastKey w64_20 = 84013434880669289759 := rfl
private lemma wk64_21 : Wit64.fastKey w64_21 = 84013434881650928940 := rfl
private lemma wk64_22 : Wit64.fastKey w64_22 = 84811304960420786571 := rfl
private lemma wk64_23 : Wit64.fastKey w64_23 = 84812451840420786571 := rfl
private lemma wk64_24 : Wit64.fastKey w64_24 = 84812451840519132368 := rfl
private lemma wk64_25 : Wit64.fastKey w64_25 = 84817039360062674453 := rfl
private lemma wk64_26 : Wit64.fastKey w64_26 = 84817039362236762489 := rfl
private lemma wk64_27 : Wit64.fastKey w64_27 = 85611468801204839861 := rfl
private lemma wk64_28 : Wit64.fastKey w64_28 = 85611468802193584420 := rfl
private lemma wk64_29 : Wit64.fastKey w64_29 = 85614909442193584420 := rfl
private lemma wk64_30 : Wit64.fastKey w64_30 = 86412779521724939462 := rfl
private lemma wk64_31 : Wit64.fastKey w64_31 = 86415073281724939462 := rfl
private lemma wk64_32 : Wit64.fastKey w64_32 = 87216384001032692318 := rfl
private lemma wk64_33 : Wit64.fastKey w64_33 = 88022282240860578061 := rfl
private lemma wk64_34 : Wit64.fastKey w64_34 = 161611796480950645781 := rfl
private lemma wk64_35 : Wit64.fastKey w64_35 = 161620971520950645781 := rfl
private lemma wk64_36 : Wit64.fastKey w64_36 = 161620971521147520037 := rfl
private lemma wk64_37 : Wit64.fastKey w64_37 = 161620971521286035520 := rfl
private lemma wk64_38 : Wit64.fastKey w64_38 = 161620971521458975791 := rfl
private lemma wk64_39 : Wit64.fastKey w64_39 = 161620971521545814839 := rfl
private lemma wk64_40 : Wit64.fastKey w64_40 = 161620971521741845143 := rfl
private lemma wk64_41 : Wit64.fastKey w64_41 = 161620971521783768601 := rfl
private lemma wk64_42 : Wit64.fastKey w64_42 = 161620971522026216955 := rfl
private lemma wk64_43 : Wit64.fastKey w64_43 = 161620971522645253125 := rfl
private lemma wk64_44 : Wit64.fastKey w64_44 = 161620971522752684990 := rfl
private lemma wk64_45 : Wit64.fastKey w64_45 = 161620971522998632337 := rfl
private lemma wk64_46 : Wit64.fastKey w64_46 = 161620971523631381909 := rfl
private lemma wk64_47 : Wit64.fastKey w64_47 = 163212124160092297658 := rfl
private lemma wk64_48 : Wit64.fastKey w64_48 = 163221299200092297658 := rfl
private lemma wk64_49 : Wit64.fastKey w64_49 = 163221299200475778638 := rfl
private lemma wk64_50 : Wit64.fastKey w64_50 = 163221299201354475556 := rfl
private lemma wk64_51 : Wit64.fastKey w64_51 = 163221299201492991039 := rfl
private lemma wk64_52 : Wit64.fastKey w64_52 = 163221299203157496615 := rfl
private lemma wk64_53 : Wit64.fastKey w64_53 = 163223592960618617140 := rfl
private lemma wk64_54 : Wit64.fastKey w64_54 = 163223592962188580226 := rfl
private lemma wk64_55 : Wit64.fastKey w64_55 = 163223592962278799696 := rfl
private lemma wk64_56 : Wit64.fastKey w64_56 = 163223592963264928480 := rfl
private lemma wk64_57 : Wit64.fastKey w64_57 = 164812451841128689157 := rfl
private lemma wk64_58 : Wit64.fastKey w64_58 = 164814745601128689157 := rfl
private lemma wk64_59 : Wit64.fastKey w64_59 = 164821626881122082616 := rfl
private lemma wk64_60 : Wit64.fastKey w64_60 = 164821626881128689157 := rfl
private lemma wk64_61 : Wit64.fastKey w64_61 = 164821626883176675713 := rfl
private lemma wk64_62 : Wit64.fastKey w64_62 = 164823920641128689157 := rfl
private lemma wk64_63 : Wit64.fastKey w64_63 = 164823920643176675713 := rfl
private lemma wk64_64 : Wit64.fastKey w64_64 = 166421954561329038135 := rfl
private lemma wk64_65 : Wit64.fastKey w64_65 = 166424248320516288381 := rfl
private lemma wk64_66 : Wit64.fastKey w64_66 = 166428835843688919203 := rfl
private lemma wk64_67 : Wit64.fastKey w64_67 = 168022282241306732533 := rfl
private lemma wk64_68 : Wit64.fastKey w64_68 = 168029163521306732533 := rfl
private lemma wk64_69 : Wit64.fastKey w64_69 = 321620971520984046902 := rfl
private lemma wk64_70 : Wit64.fastKey w64_70 = 321620971522901075333 := rfl
private lemma wk64_71 : Wit64.fastKey w64_71 = 321620971523887204117 := rfl
private lemma wk64_72 : Wit64.fastKey w64_72 = 323214417922229818910 := rfl
private lemma wk64_73 : Wit64.fastKey w64_73 = 323223592962229818910 := rfl
private lemma wk64_74 : Wit64.fastKey w64_74 = 323223592963624870804 := rfl
private lemma wk64_75 : Wit64.fastKey w64_75 = 323241943040417812628 := rfl
private lemma wk64_76 : Wit64.fastKey w64_76 = 323241943041326410928 := rfl
private lemma wk64_77 : Wit64.fastKey w64_77 = 323241943042638742020 := rfl
private lemma wk64_78 : Wit64.fastKey w64_78 = 324826214401262898648 := rfl
private lemma wk64_79 : Wit64.fastKey w64_79 = 326428835840107682428 := rfl
private lemma wk64_80 : Wit64.fastKey w64_80 = 326447185921969481724 := rfl
private lemma wk64_81 : Wit64.fastKey w64_81 = 329652428800891298318 := rfl
private lemma wk64_82 : Wit64.fastKey w64_82 = 1281620971524068136408 := rfl
private lemma wk64_83 : Wit64.fastKey w64_83 = 1283241943042007780888 := rfl
private lemma wk64_84 : Wit64.fastKey w64_84 = 1286483886080435112610 := rfl
private lemma wk64_85 : Wit64.fastKey w64_85 = 1292967772160000000000 := rfl
private def wits64 : List Wit64 := [w64_0, w64_1, w64_2, w64_3, w64_4, w64_5, w64_6, w64_7, w64_8, w64_9, w64_10, w64_11, w64_12, w64_13, w64_14, w64_15, w64_16, w64_17, w64_18, w64_19, w64_20, w64_21, w64_22, w64_23, w64_24, w64_25, w64_26, w64_27, w64_28, w64_29, w64_30, w64_31, w64_32, w64_33, w64_34, w64_35, w64_36, w64_37, w64_38, w64_39, w64_40, w64_41, w64_42, w64_43, w64_44, w64_45, w64_46, w64_47, w64_48, w64_49, w64_50, w64_51, w64_52, w64_53, w64_54, w64_55, w64_56, w64_57, w64_58, w64_59, w64_60, w64_61, w64_62, w64_63, w64_64, w64_65, w64_66, w64_67, w64_68, w64_69, w64_70, w64_71, w64_72, w64_73, w64_74, w64_75, w64_76, w64_77, w64_78, w64_79, w64_80, w64_81, w64_82, w64_83, w64_84, w64_85]

private lemma wits64_strict : isStrictInc (wits64.map Wit64.fastKey) = true := by
  have hm : wits64.map Wit64.fastKey = [80810485761287526381, 80810485761722477961, 80810485762659169988, 81610649600095141645, 81611796480523115330, 81611796482199098653, 82410813440841437302, 82410813442513306195, 82411960322513306195, 82413107202021264844, 82413107202181482322, 83210977281546896086, 83212124161546896086, 83212124161787098535, 83214417921047876840, 83214417921345714739, 84011141121650928940, 84011141122339448213, 84012288000669289759, 84012288001650928940, 84013434880669289759, 84013434881650928940, 84811304960420786571, 84812451840420786571, 84812451840519132368, 84817039360062674453, 84817039362236762489, 85611468801204839861, 85611468802193584420, 85614909442193584420, 86412779521724939462, 86415073281724939462, 87216384001032692318, 88022282240860578061, 161611796480950645781, 161620971520950645781, 161620971521147520037, 161620971521286035520, 161620971521458975791, 161620971521545814839, 161620971521741845143, 161620971521783768601, 161620971522026216955, 161620971522645253125, 161620971522752684990, 161620971522998632337, 161620971523631381909, 163212124160092297658, 163221299200092297658, 163221299200475778638, 163221299201354475556, 163221299201492991039, 163221299203157496615, 163223592960618617140, 163223592962188580226, 163223592962278799696, 163223592963264928480, 164812451841128689157, 164814745601128689157, 164821626881122082616, 164821626881128689157, 164821626883176675713, 164823920641128689157, 164823920643176675713, 166421954561329038135, 166424248320516288381, 166428835843688919203, 168022282241306732533, 168029163521306732533, 321620971520984046902, 321620971522901075333, 321620971523887204117, 323214417922229818910, 323223592962229818910, 323223592963624870804, 323241943040417812628, 323241943041326410928, 323241943042638742020, 324826214401262898648, 326428835840107682428, 326447185921969481724, 329652428800891298318, 1281620971524068136408, 1283241943042007780888, 1286483886080435112610, 1292967772160000000000] := by
    simp only [wits64, List.map_cons, List.map_nil, wk64_0, wk64_1, wk64_2, wk64_3, wk64_4, wk64_5, wk64_6, wk64_7, wk64_8, wk64_9, wk64_10, wk64_11, wk64_12, wk64_13, wk64_14, wk64_15, wk64_16, wk64_17, wk64_18, wk64_19, wk64_20, wk64_21, wk64_22, wk64_23, wk64_24, wk64_25, wk64_26, wk64_27, wk64_28, wk64_29, wk64_30, wk64_31, wk64_32, wk64_33, wk64_34, wk64_35, wk64_36, wk64_37, wk64_38, wk64_39, wk64_40, wk64_41, wk64_42, wk64_43, wk64_44, wk64_45, wk64_46, wk64_47, wk64_48, wk64_49, wk64_50, wk64_51, wk64_52, wk64_53, wk64_54, wk64_55, wk64_56, wk64_57, wk64_58, wk64_59, wk64_60, wk64_61, wk64_62, wk64_63, wk64_64, wk64_65, wk64_66, wk64_67, wk64_68, wk64_69, wk64_70, wk64_71, wk64_72, wk64_73, wk64_74, wk64_75, wk64_76, wk64_77, wk64_78, wk64_79, wk64_80, wk64_81, wk64_82, wk64_83, wk64_84, wk64_85]
  rw [hm]; rfl

private lemma g_64_ge_93 : 93 ≤ g 64 := by
  let ab64 : List FiniteGrp.{0} := [
    FiniteGrp.of (Multiplicative (ZMod 64)),
    FiniteGrp.of (Multiplicative (ZMod 32) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 16) × Multiplicative (ZMod 4)),
    FiniteGrp.of (Multiplicative (ZMod 16) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 8)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 4) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
  ]
  have h := add_le_g_of_exp4_split 64
    wits64 Wit64.toGrp
    (fun w _ => w.card_eq)
    (fun w _ x => w.pow_four x)
    (by
      have heq : (wits64.map fun w => grpKey w.toGrp) = wits64.map Wit64.fastKey :=
        List.map_congr_left fun w _ => w.grpKey_eq
      rw [heq]; exact nodup_of_isStrictInc wits64_strict)
    ab64 id
    (fun G hG => by
      simp only [ab64, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [id_eq, natCard_of, Fintype.card_prod, card_mult_zmod])
    (fun G hG => by
      simp only [ab64, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change powCard (Multiplicative (ZMod 64)) 4 < 64
        rw [powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 32) × Multiplicative (ZMod 2)) 4 < 64
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 4)) 4 < 64
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4 < 64
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 8)) 4 < 64
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) 4 < 64
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4 < 64
        simp only [powCard_prod, powCard_mult_zmod]; decide)
    ⟨fun G => ((powCard G 2 * 100 + powCard G 4) * 100 + powCard G 8) * 100 + powCard G 16,
     fun G H ⟨e⟩ => by dsimp only; rw [powCard_congr e 2, powCard_congr e 4, powCard_congr e 8, powCard_congr e 16],
     by
       change [
         ((powCard (Multiplicative (ZMod 64)) 2 * 100 + powCard (Multiplicative (ZMod 64)) 4) * 100 + powCard (Multiplicative (ZMod 64)) 8) * 100 + powCard (Multiplicative (ZMod 64)) 16,
         ((powCard (Multiplicative (ZMod 32) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 32) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 32) × Multiplicative (ZMod 2)) 8) * 100 + powCard (Multiplicative (ZMod 32) × Multiplicative (ZMod 2)) 16,
         ((powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 4)) 2 * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 4)) 4) * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 4)) 8) * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 4)) 16,
         ((powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 8) * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 16,
         ((powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 8)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 8)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 8)) 8) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 8)) 16,
         ((powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) 8) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) 16,
         ((powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 8) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 16
       ].Nodup
       simp only [powCard_prod, powCard_mult_zmod]; decide⟩
  exact le_trans (by decide) h

end Erdos1160H3Lower

namespace Erdos1160H3Upper

open CategoryTheory Erdos1160

private lemma zmod2_eq (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
private lemma zmod3_eq (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide
@[local simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[local simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
private lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by revert u; decide
private lemma zmod3_one_add_one : (1 : ZMod 3) + 1 = 2 := rfl
private lemma zmod3_neg_one : -(1 : ZMod 3) = 2 := rfl
private lemma zmod4_eq (u : ZMod 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by revert u; decide
private lemma one_lt_natCard_of_nontrivial {α : Type*} [Finite α] [Nontrivial α] :
    1 < Nat.card α := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma subsingleton_of_natCard_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  let _ := Fintype.ofFinite α
  exact Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])

private lemma nontrivial_of_one_lt_natCard {α : Type*} [Finite α] (h : 1 < Nat.card α) :
    Nontrivial α := by
  let _ := Fintype.ofFinite α
  exact Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])

private lemma card_mult_zmod (m : ℕ) [NeZero m] : Fintype.card (Multiplicative (ZMod m)) = m := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma orderOf_sub_eq {G : Type*} [Group G] {H : Subgroup G} (x : H) :
    orderOf x = orderOf x.1 :=
  (orderOf_injective H.subtype H.subtype_injective x).symm

private lemma sg_eq_of_le_card {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hc : Nat.card K ≤ Nat.card H) : H = K := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let sH := Finset.univ.filter fun g : G => g ∈ H
  let sK := Finset.univ.filter fun g : G => g ∈ K
  have hsub : sH ⊆ sK := fun g hg => by
    simp only [sH, sK, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact hle hg
  have hcardH : sH.card = Nat.card H := by rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  have hcardK : sK.card = Nat.card K := by rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  have heq : sH = sK := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext g; have := Finset.ext_iff.mp heq g; simpa [sH, sK] using this

private lemma sg_eq_top_of_card {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hc : Nat.card H = Nat.card G) : H = ⊤ :=
  sg_eq_of_le_card le_top (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hc])

private lemma sg_eq_bot_of_card {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hc : Nat.card H ≤ 1) : H = ⊥ :=
  (sg_eq_of_le_card bot_le (by rw [show Nat.card (⊥ : Subgroup G) = 1 from Nat.card_unique]; exact hc)).symm

private lemma sg_card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hlt : H < K) : Nat.card H < Nat.card K := by
  by_contra h; push Not at h
  exact hlt.ne (sg_eq_of_le_card hlt.le h)

private lemma mem_sylow_smul {G : Type*} [Group G] {p : ℕ} (g x : G) (P : Sylow p G) :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ ∃ y ∈ (P : Subgroup G), g * y * g⁻¹ = x := by
  change x ∈ ((g • P : Sylow p G) : Set G) ↔ _
  rw [Sylow.coe_smul]; rfl

private lemma sg_normal_of_index_two {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hidx : H.index = 2) : H.Normal := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  constructor; intro h hh g
  by_cases hg : g ∈ H
  · exact H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)
  · by_contra hnot
    -- g ∉ H and g*h*g⁻¹ ∉ H; since [G : H] = 2, g⁻¹ * (g*h*g⁻¹) ∈ H → h*g⁻¹ ∈ H → g ∈ H!
    have hqcard : Nat.card (G ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hidx]
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    let q0 : G ⧸ H := (1 : G)
    let q1 : G ⧸ H := QuotientGroup.mk g
    let q2 : G ⧸ H := QuotientGroup.mk (g * h * g⁻¹)
    have h01 : q0 ≠ q1 := fun he => hg (by
      have := QuotientGroup.leftRel_apply.mp (Quotient.exact he.symm); simpa using this)
    have h02 : q0 ≠ q2 := fun he => hnot (by
      have := QuotientGroup.leftRel_apply.mp (Quotient.exact he.symm)
      simpa [mul_assoc] using H.inv_mem this)
    have h12 : q1 = q2 := by
      by_contra hne
      have h3 : ({q0, q1, q2} : Finset (G ⧸ H)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair hne]
      have hle := Finset.card_le_univ ({q0, q1, q2} : Finset (G ⧸ H))
      rw [← Nat.card_eq_fintype_card, hqcard] at hle; omega
    have hm : g⁻¹ * (g * h * g⁻¹) ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact h12)
    have hginv : g⁻¹ ∈ H := by
      have := H.mul_mem (H.inv_mem hh) hm; simpa [mul_assoc] using this
    exact hg (by simpa using H.inv_mem hginv)

private abbrev grpSetoid : Setoid FiniteGrp.{0} :=
  CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}

private lemma mulEquiv_of_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

private lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

private lemma qmk_eq_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) :
    Quotient.mk grpSetoid G = Quotient.mk grpSetoid H :=
  Quotient.sound (finiteGrp_iso_of_mulEquiv e)

private lemma ncard_image_le_of_fiber_subsingleton {α β ι : Type*} [Fintype ι]
    (f : α → β) (S : Set α) (P : ι → α → Prop)
    (hcov : ∀ x ∈ S, ∃ i : ι, P i x)
    (hsub : ∀ i x y, P i x → P i y → f x = f y) :
    (f '' S).ncard ≤ Fintype.card ι := by
  classical
  let pick : ι → Finset β := fun i =>
    if h : ∃ x, P i x then {f h.choose} else ∅
  let U : Finset β := Finset.univ.biUnion pick
  have hincl : f '' S ⊆ (U : Set β) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcov x hx with ⟨i, hi⟩
    simp only [Finset.mem_coe, U, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨i, ?_⟩
    have hex : ∃ y, P i y := ⟨x, hi⟩
    dsimp only [pick]
    rw [dif_pos hex, Finset.mem_singleton]
    exact hsub i x hex.choose hi hex.choose_spec
  calc (f '' S).ncard
      ≤ (U : Set β).ncard := Set.ncard_le_ncard hincl U.finite_toSet
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ ∑ i : ι, (pick i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => by
        dsimp only [pick]; split_ifs <;> simp
    _ = Fintype.card ι := by simp

private lemma ncard_image_le_of_weighted_cover {α β ι : Type*} [Fintype ι]
    (f : α → β) (S : Set α) (P : ι → α → Prop) (w : ι → ℕ)
    (hcov : ∀ x ∈ S, ∃ i : ι, P i x)
    (hfin : ∀ i, (f '' {x ∈ S | P i x}).Finite)
    (hbd : ∀ i, (f '' {x ∈ S | P i x}).ncard ≤ w i) :
    (f '' S).ncard ≤ ∑ i : ι, w i := by
  classical
  have hsub : f '' S ⊆ ⋃ i : ι, f '' {x ∈ S | P i x} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcov x hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, x, ⟨hx, hi⟩, rfl⟩
  have hUfin : (⋃ i : ι, f '' {x ∈ S | P i x}).Finite := Set.finite_iUnion hfin
  have hstep : ∀ T : Finset ι,
      (⋃ i ∈ T, f '' {x ∈ S | P i x}).ncard ≤ ∑ i ∈ T, (f '' {x ∈ S | P i x}).ncard := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  calc (f '' S).ncard
      ≤ (⋃ i : ι, f '' {x ∈ S | P i x}).ncard := Set.ncard_le_ncard hsub hUfin
    _ = (⋃ i ∈ (Finset.univ : Finset ι), f '' {x ∈ S | P i x}).ncard := by simp
    _ ≤ ∑ i : ι, (f '' {x ∈ S | P i x}).ncard := hstep Finset.univ
    _ ≤ ∑ i : ι, w i := Finset.sum_le_sum fun i _ => hbd i

private lemma ncard_image_le_of_surj_fin {α β ι : Type*} [Fintype ι]
    (f : α → β) (S : Set α) (g : ι → β)
    (hcov : ∀ x ∈ S, ∃ i : ι, f x = g i) :
    (f '' S).Finite ∧ (f '' S).ncard ≤ Fintype.card ι := by
  classical
  have hsub : f '' S ⊆ ((Finset.univ.image g : Finset β) : Set β) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcov x hx with ⟨i, hi⟩
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i, hi.symm⟩
  refine ⟨(Finset.univ.image g).finite_toSet.subset hsub, ?_⟩
  calc (f '' S).ncard
      ≤ ((Finset.univ.image g : Finset β) : Set β).ncard :=
        Set.ncard_le_ncard hsub (Finset.univ.image g).finite_toSet
    _ = (Finset.univ.image g).card := Set.ncard_coe_finset _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card ι := Finset.card_univ

/-! ### Semidirect product splitting & transport -/

private noncomputable def semidirect_of_normal_coprime {G : Type*} [Group G] [Finite G]
    (N P : Subgroup G) [hN : N.Normal]
    (hmul : Nat.card N * Nat.card P = Nat.card G)
    (hcop : (Nat.card N).Coprime (Nat.card P)) :
    Σ φ : P →* MulAut N, G ≃* N ⋊[φ] P := by
  classical
  let φ : P →* MulAut N :=
    { toFun := fun p =>
        { toFun := fun n => ⟨p.1 * n.1 * p.1⁻¹, hN.conj_mem n.1 n.2 p.1⟩
          invFun := fun n => ⟨p.1⁻¹ * n.1 * p.1, by
            have := hN.conj_mem n.1 n.2 p.1⁻¹; simpa using this⟩
          left_inv := fun n => Subtype.ext (by group)
          right_inv := fun n => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change p.1 * (a.1 * b.1) * p.1⁻¹ = (p.1 * a.1 * p.1⁻¹) * (p.1 * b.1 * p.1⁻¹); group) }
      map_one' := by ext n; simp
      map_mul' := fun a b => by ext n; simp [mul_assoc] }
  let f : N ⋊[φ] P →* G :=
    SemidirectProduct.lift N.subtype P.subtype (fun p => by
      ext n
      show p.1 * n.1 * p.1⁻¹ = p.1 * n.1 * p.1⁻¹
      rfl)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hmul1 : x.left.1 * x.right.1 = 1 := by
      have : f (SemidirectProduct.inl x.left * SemidirectProduct.inr x.right) = 1 := by
        rwa [SemidirectProduct.inl_left_mul_inr_right]
      rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at this
      exact this
    have hmemP : x.left.1 ∈ P := by
      have : x.left.1 = x.right.1⁻¹ := eq_inv_of_mul_eq_one_left hmul1
      rw [this]; exact P.inv_mem x.right.2
    have hordN : orderOf x.left.1 ∣ Nat.card N := by
      rw [← orderOf_sub_eq x.left]; exact orderOf_dvd_natCard x.left
    have hordP : orderOf x.left.1 ∣ Nat.card P := by
      have : orderOf (⟨x.left.1, hmemP⟩ : P) = orderOf x.left.1 := orderOf_sub_eq _
      rw [← this]; exact orderOf_dvd_natCard (⟨x.left.1, hmemP⟩ : P)
    have hord1 : orderOf x.left.1 = 1 := Nat.eq_one_of_dvd_coprimes hcop hordN hordP
    have hl : x.left = 1 := Subtype.ext (orderOf_eq_one_iff.mp hord1)
    have hr : x.right = 1 := Subtype.ext (by
      have hxl : x.left.1 = 1 := congrArg Subtype.val hl
      simpa [hxl] using hmul1)
    ext <;> simp [hl, hr]
  have hbij : Function.Bijective f := by
    haveI : Finite (N ⋊[φ] P) := Finite.of_equiv (N × P) ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.left, x.right), fun _ => rfl, fun _ => rfl⟩
    haveI : Fintype (N ⋊[φ] P) := Fintype.ofFinite _
    haveI : Fintype G := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, SemidirectProduct.card, hmul]
  exact ⟨φ, (MulEquiv.ofBijective f hbij).symm⟩

private def semidirect_congr {N N' P P' : Type*} [Group N] [Group N'] [Group P] [Group P']
    {φ : P →* MulAut N} {φ' : P' →* MulAut N'}
    (eN : N ≃* N') (eP : P ≃* P')
    (hcomp : ∀ p n, eN (φ p n) = φ' (eP p) (eN n)) :
    N ⋊[φ] P ≃* N' ⋊[φ'] P' where
  toFun x := ⟨eN x.left, eP x.right⟩
  invFun y := ⟨eN.symm y.left, eP.symm y.right⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext
    · simp [SemidirectProduct.mul_left, map_mul, hcomp]
    · simp [SemidirectProduct.mul_right, map_mul]

private def semidirect_transport {N N' P P' : Type*} [Group N] [Group N'] [Group P] [Group P']
    (φ : P →* MulAut N) (eN : N ≃* N') (eP : P ≃* P') :
    Σ φ' : P' →* MulAut N', N ⋊[φ] P ≃* N' ⋊[φ'] P' :=
  let φ' : P' →* MulAut N' :=
    { toFun := fun p' => (eN.symm.trans (φ (eP.symm p'))).trans eN
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp [MulEquiv.trans_apply] }
  ⟨φ', semidirect_congr eN eP (fun p n => by simp [φ', MulEquiv.trans_apply])⟩

private lemma finite_semidirect {N P : Type*} [Group N] [Group P] [Finite N] [Finite P]
    (φ : P →* MulAut N) : Finite (N ⋊[φ] P) :=
  Finite.of_equiv (N × P)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma prime_card_mulEquiv_zmod {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : Nat.card G = p) : Nonempty (G ≃* Multiplicative (ZMod p)) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = p := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
      Nat.card_congr Subgroup.topEquiv.toEquiv, hG]
  let f : Multiplicative (ZMod p) →* G :=
    { toFun := fun a => g ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        show g ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b : ZMod p).val) =
          g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add, pow_eq_pow_iff_modEq, hord]
        exact Nat.mod_modEq _ _ }
  have hfinj : Function.Injective f := by
    intro a b hab
    change g ^ (Multiplicative.toAdd a).val = g ^ (Multiplicative.toAdd b).val at hab
    have hmod : (Multiplicative.toAdd a).val ≡ (Multiplicative.toAdd b).val [MOD p] := by
      have := pow_eq_pow_iff_modEq.mp hab; rwa [hord] at this
    have hltA := ZMod.val_lt (Multiplicative.toAdd a)
    have hltB := ZMod.val_lt (Multiplicative.toAdd b)
    have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] using hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p hval)
  haveI : Fintype G := Fintype.ofFinite G
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [card_mult_zmod, ← Nat.card_eq_fintype_card, hG]⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma cyclic_card_mulEquiv_zmod {G : Type*} [Group G] [Finite G] {n : ℕ} [NeZero n]
    (hG : Nat.card G = n) (g : G) (hord : orderOf g = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  let f : Multiplicative (ZMod n) →* G :=
    { toFun := fun a => g ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        show g ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b : ZMod n).val) =
          g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add, pow_eq_pow_iff_modEq, hord]
        exact Nat.mod_modEq _ _ }
  have hfinj : Function.Injective f := by
    intro a b hab
    change g ^ (Multiplicative.toAdd a).val = g ^ (Multiplicative.toAdd b).val at hab
    have hmod : (Multiplicative.toAdd a).val ≡ (Multiplicative.toAdd b).val [MOD n] := by
      have := pow_eq_pow_iff_modEq.mp hab; rwa [hord] at this
    have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] using hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hval)
  haveI : Fintype G := Fintype.ofFinite G
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [card_mult_zmod, ← Nat.card_eq_fintype_card, hG]⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private def negAut3 : MulAut (Multiplicative (ZMod 3)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

private lemma mulAut_zmod3_eq (α : MulAut (Multiplicative (ZMod 3))) :
    α = 1 ∨ α = negAut3 := by
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  have hcase : Multiplicative.toAdd (α g) = 0 ∨
      Multiplicative.toAdd (α g) = 1 ∨ Multiplicative.toAdd (α g) = 2 := by
    exact zmod3_eq (Multiplicative.toAdd (α g))
  rcases hcase with h0 | h1 | h2
  · exfalso
    have hαg : α g = 1 := Multiplicative.toAdd.injective h0
    have : g = 1 := α.injective (hαg.trans (map_one α).symm)
    have : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd this
    revert this; decide
  · left; ext x
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 ∨ Multiplicative.toAdd x = 2 := by
      exact zmod3_eq (Multiplicative.toAdd x)
    rcases hx with hx0 | hx1 | hx2
    · have : x = 1 := Multiplicative.toAdd.injective hx0; subst this; simp
    · have : x = g := Multiplicative.toAdd.injective hx1; subst this; exact h1
    · have : x = g * g := Multiplicative.toAdd.injective (by rw [hx2, toAdd_mul]; exact zmod3_one_add_one.symm)
      subst this
      have hg1 : α g = g := Multiplicative.toAdd.injective h1
      simp [map_mul, hg1]
  · right; ext x
    have hg2 : α g = g⁻¹ := Multiplicative.toAdd.injective (by rw [h2, toAdd_inv]; exact zmod3_neg_one.symm)
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 ∨ Multiplicative.toAdd x = 2 := by
      exact zmod3_eq (Multiplicative.toAdd x)
    rcases hx with hx0 | hx1 | hx2
    · have : x = 1 := Multiplicative.toAdd.injective hx0; subst this; simp [negAut3]
    · have : x = g := Multiplicative.toAdd.injective hx1; subst this; exact congrArg Multiplicative.toAdd hg2
    · have : x = g * g := Multiplicative.toAdd.injective (by rw [hx2, toAdd_mul]; exact zmod3_one_add_one.symm)
      subst this
      change Multiplicative.toAdd (α (g * g)) = Multiplicative.toAdd (g * g)⁻¹
      rw [map_mul, hg2, mul_inv_rev]

private noncomputable def mulAut3EquivZMod2 :
    MulAut (Multiplicative (ZMod 3)) ≃* Multiplicative (ZMod 2) := by
  classical
  have hne : (1 : MulAut (Multiplicative (ZMod 3))) ≠ negAut3 := by
    intro h
    have := congrArg (fun f : MulAut (Multiplicative (ZMod 3)) =>
      Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ZMod 3)))) h
    revert this; decide
  exact {
    toFun := fun α => if α = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
    invFun := fun b => if b = 1 then 1 else negAut3
    left_inv := fun α => by
      rcases mulAut_zmod3_eq α with rfl | rfl
      · simp
      · simp [hne.symm]
    right_inv := fun b => by
      rcases zmod2_eq (Multiplicative.toAdd b) with h | h
      · have : b = 1 := Multiplicative.toAdd.injective h; subst this; simp
      · have hb : b = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h
        subst hb; simp [hne.symm]
    map_mul' := fun α β => by
      rcases mulAut_zmod3_eq α with rfl | rfl <;> rcases mulAut_zmod3_eq β with rfl | rfl
      · simp
      · simp [hne.symm]
      · simp [hne.symm]
      · have hsq : negAut3 * negAut3 = 1 := by ext x; simp [negAut3]
        simp [hsq, hne.symm]
        apply Multiplicative.toAdd.injective; decide
  }

private lemma card_hom_mulAut3_le_of_gens {P : Type*} [Group P] [Finite P] {k : ℕ}
    (s : Fin k → P) (hs : Subgroup.closure (Set.range s) = ⊤) :
    Nat.card (P →* MulAut (Multiplicative (ZMod 3))) ≤ 2 ^ k := by
  classical
  have hinj : Function.Injective
      (fun (φ : P →* MulAut (Multiplicative (ZMod 3))) (i : Fin k) => mulAut3EquivZMod2 (φ (s i))) := by
    intro φ₁ φ₂ h
    apply MonoidHom.ext; intro x
    have hx : x ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [map_mul, ha, hb])
      (fun a _ ha => by simp [map_inv, ha]) hx
    rintro _ ⟨i, rfl⟩
    exact mulAut3EquivZMod2.injective (congrFun h i)
  haveI : Fintype (P →* MulAut (Multiplicative (ZMod 3))) :=
    Fintype.ofInjective _ hinj
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card (P →* MulAut (Multiplicative (ZMod 3)))
      ≤ Fintype.card (Fin k → Multiplicative (ZMod 2)) := Fintype.card_le_of_injective _ hinj
    _ = 2 ^ k := by simp [Fintype.card_fun, ZMod.card]

/-! ### Elementary abelian shear involution: at most 2 orbits on `Hom(C_2^a, C_2)` -/

private lemma elemAbelian_hom_zmod2_orbit {a : ℕ} (ha : 0 < a)
    (φ : (Fin a → ZMod 2) →+ ZMod 2) :
    φ = 0 ∨ ∃ τ : AddAut (Fin a → ZMod 2), ∀ x, φ (τ x) = x ⟨0, ha⟩ := by
  classical
  let z0 : Fin a := ⟨0, ha⟩
  by_cases h0 : φ = 0
  · exact Or.inl h0
  · right
    have hbasis : ∀ x : Fin a → ZMod 2, x = ∑ i : Fin a, Pi.single i (x i) := by
      intro x; ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hφ_eval : ∀ x : Fin a → ZMod 2, φ x = ∑ i : Fin a, x i * φ (Pi.single i 1) := by
      intro x
      conv_lhs => rw [hbasis x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq (x i) with hxi | hxi <;> simp [hxi]
    have hex : ∃ i : Fin a, φ (Pi.single i 1) = 1 := by
      by_contra hall
      push Not at hall
      apply h0; apply AddMonoidHom.ext; intro x; rw [hφ_eval x]
      simp only [AddMonoidHom.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : φ (Pi.single i 1) = 0 := by
        rcases zmod2_eq (φ (Pi.single i 1)) with hv | hv
        · exact hv
        · exact absurd hv (hall i)
      simp [hi]
    rcases hex with ⟨i0, hi0⟩
    let sw : AddAut (Fin a → ZMod 2) :=
      { toFun := fun x j => x (Equiv.swap z0 i0 j)
        invFun := fun x j => x (Equiv.swap z0 i0 j)
        left_inv := fun x => by ext j; simp
        right_inv := fun x => by ext j; simp
        map_add' := fun x y => by ext j; rfl }
    let ψ : (Fin a → ZMod 2) →+ ZMod 2 := φ.comp sw.toAddMonoidHom
    have hψ0 : ψ (Pi.single z0 1) = 1 := by
      have hsw : sw (Pi.single z0 1) = Pi.single i0 1 := by
        ext j; simp only [sw, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.single_apply]
        by_cases hj : j = i0
        · subst hj; simp
        · have : Equiv.swap z0 i0 j ≠ z0 := fun h => hj (by
            have := congrArg (Equiv.swap z0 i0) h; simpa using this)
          simp [hj, this]
      change φ (sw (Pi.single z0 1)) = 1
      rw [hsw, hi0]
    let shFun : (Fin a → ZMod 2) → (Fin a → ZMod 2) := fun x j =>
      if j = z0 then x z0 + ∑ k ∈ Finset.univ.filter (· ≠ z0), x k * ψ (Pi.single k 1)
      else x j
    have hz2 : ∀ u : ZMod 2, u + u = 0 := fun u => by fin_cases u <;> rfl
    let sh : AddAut (Fin a → ZMod 2) :=
      { toFun := shFun
        invFun := shFun
        left_inv := fun x => by
          ext j; dsimp only [shFun]
          by_cases hj : j = z0
          · subst hj; simp only [↓reduceIte]
            have hsum : ∑ k ∈ Finset.univ.filter (· ≠ z0),
                (if k = z0 then x z0 + ∑ m ∈ Finset.univ.filter (· ≠ z0), x m * ψ (Pi.single m 1)
                 else x k) * ψ (Pi.single k 1) =
                ∑ k ∈ Finset.univ.filter (· ≠ z0), x k * ψ (Pi.single k 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [if_neg (Finset.mem_filter.mp hk).2]
            rw [hsum, add_assoc, hz2, add_zero]
          · simp only [hj, ↓reduceIte]
        right_inv := fun x => by
          ext j; dsimp only [shFun]
          by_cases hj : j = z0
          · subst hj; simp only [↓reduceIte]
            have hsum : ∑ k ∈ Finset.univ.filter (· ≠ z0),
                (if k = z0 then x z0 + ∑ m ∈ Finset.univ.filter (· ≠ z0), x m * ψ (Pi.single m 1)
                 else x k) * ψ (Pi.single k 1) =
                ∑ k ∈ Finset.univ.filter (· ≠ z0), x k * ψ (Pi.single k 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [if_neg (Finset.mem_filter.mp hk).2]
            rw [hsum, add_assoc, hz2, add_zero]
          · simp only [hj, ↓reduceIte]
        map_add' := fun x y => by
          ext j; dsimp only [shFun, Pi.add_apply]
          split_ifs
          · simp only [add_mul, Finset.sum_add_distrib]; ring
          · rfl }
    refine ⟨sh.trans sw, fun x => ?_⟩
    change ψ (sh x) = x z0
    have hψ_eval : ∀ y : Fin a → ZMod 2, ψ y = ∑ i : Fin a, y i * ψ (Pi.single i 1) := by
      intro y
      conv_lhs => rw [hbasis y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq (y i) with hyi | hyi <;> simp [hyi]
    rw [hψ_eval (sh x), ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have herase : Finset.univ.erase z0 = Finset.univ.filter (· ≠ z0) := by
      ext k; simp
    rw [herase]
    have h0term : sh x z0 * ψ (Pi.single z0 1) =
        x z0 + ∑ k ∈ Finset.univ.filter (· ≠ z0), x k * ψ (Pi.single k 1) := by
      simp [sh, shFun, hψ0]
    have hrest : ∑ k ∈ Finset.univ.filter (· ≠ z0), sh x k * ψ (Pi.single k 1) =
        ∑ k ∈ Finset.univ.filter (· ≠ z0), x k * ψ (Pi.single k 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [sh, shFun, (Finset.mem_filter.mp hk).2]
    rw [h0term, hrest, add_assoc, hz2, add_zero]

/-! ### Burnside Frattini-kernel & unique nontrivial `P ⋊ C_3` for `d(P) ≤ 3` -/

private lemma elem_abelian_frattini_quot {P : Type*} [Group P] [Finite P] {p e : ℕ} [hp : Fact p.Prime]
    (hP : Nat.card P = p ^ e) :
    (∀ x : P ⧸ frattini P, x ^ p = 1) ∧ (∀ x y : P ⧸ frattini P, x * y = y * x) := by
  have h2P : IsPGroup p P := IsPGroup.of_card hP
  haveI : Group.IsNilpotent P := h2P.isNilpotent
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
  have hcoatom : ∀ M : Subgroup P, IsCoatom M →
      (∀ g : P, g ^ p ∈ M) ∧ (∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ M) := by
    intro M hM
    have hlt : M < Subgroup.normalizer M := hnc M (lt_top_iff_ne_top.mpr hM.1)
    haveI hMnorm : M.Normal := Subgroup.normalizer_eq_top_iff.mp (hM.2 (Subgroup.normalizer M) hlt)
    have hpQ : IsPGroup p (P ⧸ M) := h2P.to_quotient M
    haveI hQnt : Nontrivial (P ⧸ M) := by
      have hex : ∃ g0 : P, g0 ∉ M := by
        by_contra h; push Not at h; exact hM.1 (eq_top_iff.mpr fun y _ => h y)
      obtain ⟨g0, hg0⟩ := hex
      exact ⟨⟨QuotientGroup.mk g0, 1, fun heq => hg0 ((QuotientGroup.eq_one_iff g0).mp heq)⟩⟩
    have hQcard : Nat.card (P ⧸ M) = p := by
      obtain ⟨q, hq1⟩ := exists_ne (1 : P ⧸ M)
      obtain ⟨k, hk⟩ := hpQ q
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hm; exact hq1 (orderOf_eq_one_iff.mp hm)
      let x : P ⧸ M := q ^ (p ^ (m - 1))
      have hxp : x ^ p = 1 := by
        dsimp only [x]; rw [← pow_mul, ← pow_succ, show m - 1 + 1 = m by omega, ← hm]
        exact pow_orderOf_eq_one q
      have hx1 : x ≠ 1 := by
        intro hx
        have hd : orderOf q ∣ p ^ (m - 1) := orderOf_dvd_of_pow_eq_one hx
        rw [hm] at hd
        have := Nat.le_of_dvd (Nat.pow_pos hp.out.pos) hd
        have := Nat.pow_lt_pow_right hp.out.one_lt (show m - 1 < m by omega)
        omega
      have hordx : orderOf x = p :=
        ((Nat.Prime.dvd_iff_eq hp.out (orderOf_eq_one_iff.not.mpr hx1)).mp
          (orderOf_dvd_of_pow_eq_one hxp)).symm
      let K : Subgroup P := (Subgroup.zpowers x).comap (QuotientGroup.mk' M)
      have hMK : M ≤ K := fun y hy => by
        change QuotientGroup.mk' M y ∈ Subgroup.zpowers x
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]
        exact (Subgroup.zpowers x).one_mem
      have hMKlt : M < K := lt_of_le_of_ne hMK fun heq => by
        obtain ⟨g1, hg1⟩ := QuotientGroup.mk'_surjective M x
        have hg1K : g1 ∈ K := by
          change QuotientGroup.mk' M g1 ∈ Subgroup.zpowers x
          rw [hg1]; exact Subgroup.mem_zpowers x
        rw [← heq] at hg1K
        exact hx1 (hg1.symm.trans ((QuotientGroup.eq_one_iff g1).mpr hg1K))
      have hKtop : K = ⊤ := hM.2 K hMKlt
      have hztop : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨g1, rfl⟩ := QuotientGroup.mk'_surjective M y
        have hg1 : g1 ∈ K := by rw [hKtop]; trivial
        exact hg1
      calc Nat.card (P ⧸ M)
          = Nat.card (⊤ : Subgroup (P ⧸ M)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
        _ = Nat.card (Subgroup.zpowers x) := by rw [hztop]
        _ = orderOf x := Nat.card_zpowers x
        _ = p := hordx
    have hcyc : IsCyclic (P ⧸ M) := isCyclic_of_prime_card hQcard
    have hcomm : ∀ a b : P ⧸ M, a * b = b * a := fun a b => by
      obtain ⟨g0, hg0⟩ := hcyc.exists_generator
      obtain ⟨k₁, rfl⟩ := hg0 a; obtain ⟨k₂, rfl⟩ := hg0 b
      rw [← zpow_add, ← zpow_add, add_comm]
    refine ⟨fun g => ?_, fun g h => ?_⟩
    · have hqpow : (QuotientGroup.mk' M g) ^ p = 1 := hQcard ▸ pow_card_eq_one'
      rw [← map_pow] at hqpow; exact (QuotientGroup.eq_one_iff (g ^ p)).mp hqpow
    · have hqcomm : QuotientGroup.mk' M (g * h * g⁻¹ * h⁻¹) = 1 := by
        simp only [map_mul, map_inv]; rw [hcomm (QuotientGroup.mk' M g) (QuotientGroup.mk' M h)]; group
      exact (QuotientGroup.eq_one_iff _).mp hqcomm
  have hpow : ∀ g : P, g ^ p ∈ frattini P := fun g => by
    change g ^ p ∈ ⨅ (M : Subgroup P) (_ : IsCoatom M), M
    simp only [Subgroup.mem_iInf]; exact fun M hM => (hcoatom M hM).1 g
  have hcommP : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ frattini P := fun g h => by
    change g * h * g⁻¹ * h⁻¹ ∈ ⨅ (M : Subgroup P) (_ : IsCoatom M), M
    simp only [Subgroup.mem_iInf]; exact fun M hM => (hcoatom M hM).2 g h
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) x
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff (g ^ p)).mpr (hpow g)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) y
    have h1 : QuotientGroup.mk' (frattini P) (g * h * g⁻¹ * h⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcommP g h)
    simp only [map_mul, map_inv] at h1
    calc QuotientGroup.mk' (frattini P) g * QuotientGroup.mk' (frattini P) h
        = (QuotientGroup.mk' (frattini P) g * QuotientGroup.mk' (frattini P) h *
            (QuotientGroup.mk' (frattini P) g)⁻¹ * (QuotientGroup.mk' (frattini P) h)⁻¹) *
            (QuotientGroup.mk' (frattini P) h * QuotientGroup.mk' (frattini P) g) := by group
      _ = QuotientGroup.mk' (frattini P) h * QuotientGroup.mk' (frattini P) g := by rw [h1, one_mul]

private lemma ker_frattini_isPGroup {P : Type*} [Group P] [Finite P] {p e : ℕ} [hp : Fact p.Prime]
    (hP : Nat.card P = p ^ e) :
    ∃ π : MulAut P →* MulAut (P ⧸ frattini P), IsPGroup p π.ker := by
  classical
  let Φ := frattini P
  haveI : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  let π : MulAut P →* MulAut (P ⧸ Φ) :=
    { toFun := fun α =>
        QuotientGroup.congr Φ Φ α
          ((Subgroup.characteristic_iff_map_eq (H := Φ)).mp frattini_characteristic α)
      map_one' := by ext ⟨g⟩; rfl
      map_mul' := fun α β => by ext ⟨g⟩; rfl }
  refine ⟨π, ?_⟩
  rw [isPGroup_iff_primeFactors_card_subset hp.out.ne_zero]
  intro q hq
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ Nat.card π.ker := Nat.dvd_of_mem_primeFactors hq
  rw [hp.out.primeFactors, Finset.mem_singleton]
  by_contra hqp
  haveI : Fact q.Prime := ⟨hqprime⟩
  letI : Fintype π.ker := Fintype.ofFinite π.ker
  rw [Nat.card_eq_fintype_card] at hqdvd
  obtain ⟨α, hαord⟩ := exists_prime_orderOf_dvd_card q hqdvd
  have hαq : α.1 ^ q = 1 := congrArg Subtype.val (hαord ▸ pow_orderOf_eq_one α)
  have hαne1 : α.1 ≠ 1 := fun h1 => by
    have : α = 1 := Subtype.ext h1; rw [this, orderOf_one] at hαord
    exact hqprime.ne_one hαord.symm
  let H : Subgroup (MulAut P) := Subgroup.zpowers α.1
  have hHq : IsPGroup q H := fun ⟨β, hβ⟩ => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hβ
    refine ⟨1, Subtype.ext ?_⟩
    simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
    rw [← hk, ← zpow_natCast (α.1 ^ k) q, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hαq, one_zpow]
  have hHker : H ≤ π.ker := Subgroup.zpowers_le.mpr α.2
  let C : Subgroup P :=
    { carrier := {g : P | ∀ β : H, β.1 g = g}
      one_mem' := fun β => map_one β.1
      mul_mem' := fun hx hy β => by rw [map_mul, hx β, hy β]
      inv_mem' := fun hx β => by rw [map_inv, hx β] }
  have hCΦ : C ⊔ Φ = ⊤ := eq_top_iff.mpr fun g _ => by
    let Sg := {x : P // g⁻¹ * x ∈ Φ}
    have hact : ∀ (β : H) (x : Sg), g⁻¹ * β.1 x.1 ∈ Φ := fun β x => by
      have h1 : (QuotientGroup.mk g : P ⧸ Φ) = QuotientGroup.mk x.1 := QuotientGroup.eq.mpr x.2
      have hβker : π β.1 = 1 := hHker β.2
      have h2 : (QuotientGroup.mk (β.1 x.1) : P ⧸ Φ) = QuotientGroup.mk x.1 :=
        DFunLike.congr_fun hβker (QuotientGroup.mk x.1)
      exact QuotientGroup.eq.mp (h1.trans h2.symm)
    letI : MulAction H Sg :=
      { smul := fun β x => ⟨β.1 x.1, hact β x⟩
        one_smul := fun _ => Subtype.ext rfl
        mul_smul := fun _ _ _ => Subtype.ext rfl }
    have hcardSg : Nat.card Sg = Nat.card Φ :=
      Nat.card_congr
        { toFun := fun x => ⟨g⁻¹ * x.1, x.2⟩
          invFun := fun y => ⟨g * y.1, by simp [y.2]⟩
          left_inv := fun _ => Subtype.ext (by simp)
          right_inv := fun _ => Subtype.ext (by simp) }
    have hnotqSg : ¬ q ∣ Nat.card Sg := fun hqΦ => by
      rw [hcardSg] at hqΦ
      have hdvd : Nat.card Φ ∣ p ^ e := hP ▸ Subgroup.card_subgroup_dvd_card Φ
      exact hqp ((Nat.prime_dvd_prime_iff_eq hqprime hp.out).mp (hqprime.dvd_of_dvd_pow (hqΦ.trans hdvd)))
    obtain ⟨⟨x, hx⟩, hfix⟩ := hHq.nonempty_fixed_point_of_prime_not_dvd_card Sg hnotqSg
    have hxC : x ∈ C := fun β => congrArg Subtype.val (hfix β)
    have hge : g = x * (g⁻¹ * x)⁻¹ := by group
    rw [hge]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxC) (Subgroup.mem_sup_right (Φ.inv_mem hx))
  have hCtop : C = ⊤ := frattini_nongenerating hCΦ
  apply hαne1; ext g
  exact (show g ∈ C from hCtop ▸ Subgroup.mem_top g) ⟨α.1, Subgroup.mem_zpowers α.1⟩

private lemma elem_abelian_mulEquiv_pi_zmod2 {V : Type*} [Group V] [Finite V] {d : ℕ}
    (hV : Nat.card V = 2 ^ d) (hsq : ∀ x : V, x * x = 1) :
    Nonempty (V ≃* (Fin d → Multiplicative (ZMod 2))) := by
  classical
  have hinv : ∀ x : V, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
  have hcomm : ∀ x y : V, x * y = y * x := fun x y => by
    have h1 := hinv (x * y); rw [mul_inv_rev, hinv, hinv] at h1; exact h1.symm
  letI : AddCommGroup (Additive V) :=
    { (inferInstance : AddGroup (Additive V)) with
      add_comm := fun x y => hcomm (Additive.toMul x) (Additive.toMul y) }
  have h2v : ∀ v : Additive V, 2 • v = 0 := fun v => by
    rw [two_nsmul]; exact congrArg Additive.ofMul (hsq (Additive.toMul v))
  have hmod : ∀ (n : ℕ) (v : Additive V), (n % 2) • v = n • v := fun n v => by
    conv_rhs => rw [← Nat.div_add_mod n 2, add_nsmul, mul_nsmul, h2v v, smul_zero, zero_add]
  letI : Module (ZMod 2) (Additive V) :=
    { smul := fun c v => c.val • v
      one_smul := fun v => by change (1 : ZMod 2).val • v = v; rw [zmod2_val_one, one_smul]
      mul_smul := fun c₁ c₂ v => by
        change (c₁ * c₂).val • v = c₁.val • (c₂.val • v)
        rw [ZMod.val_mul, hmod, mul_comm, mul_nsmul]
      smul_zero := fun c => smul_zero c.val
      smul_add := fun c v w => smul_add c.val v w
      add_smul := fun c₁ c₂ v => by
        change (c₁ + c₂).val • v = c₁.val • v + c₂.val • v
        rw [ZMod.val_add, hmod, add_nsmul]
      zero_smul := fun v => by change (0 : ZMod 2).val • v = 0; simp }
  letI : Fintype (Additive V) := Fintype.ofFinite _
  have hfinrank : Module.finrank (ZMod 2) (Additive V) = d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive V)
    rw [← Nat.card_eq_fintype_card, show Nat.card (Additive V) = 2 ^ d from hV, ZMod.card 2] at h1
    exact (Nat.pow_right_injective (by norm_num) h1).symm
  let B := Module.finBasisOfFinrankEq (ZMod 2) (Additive V) hfinrank
  refine ⟨{
    toFun := fun x i => Multiplicative.ofAdd (B.equivFun (Additive.ofMul x) i)
    invFun := fun f => Additive.toMul (B.equivFun.symm (fun i => Multiplicative.toAdd (f i)))
    left_inv := fun x => by simp
    right_inv := fun f => by ext i; change Multiplicative.toAdd (Multiplicative.ofAdd (B.equivFun (B.equivFun.symm (fun j => Multiplicative.toAdd (f j))) i)) = Multiplicative.toAdd (f i); rw [toAdd_ofAdd, LinearEquiv.apply_symm_apply]
    map_mul' := fun x y => by ext i; exact congrFun (B.equivFun.map_add (Additive.ofMul x) (Additive.ofMul y)) i
  }⟩

private lemma not_nine_dvd_card_addAut_zmod2 {d : ℕ} (hd : d ≤ 3) :
    ¬ (9 ∣ Nat.card (AddAut (Fin d → ZMod 2))) := by
  classical
  haveI : Fintype (AddAut (Fin d → ZMod 2)) :=
    Fintype.ofInjective (fun f : AddAut (Fin d → ZMod 2) => (f : (Fin d → ZMod 2) → (Fin d → ZMod 2)))
      DFunLike.coe_injective
  rw [Nat.card_eq_fintype_card]
  interval_cases d
  · haveI : Subsingleton (AddAut (Fin 0 → ZMod 2)) :=
      ⟨fun f g => by ext x i; exact Fin.elim0 i⟩
    have : Fintype.card (AddAut (Fin 0 → ZMod 2)) = 1 := Fintype.card_unique
    omega
  · haveI : Subsingleton (AddAut (Fin 1 → ZMod 2)) := ⟨fun f g => by
      have hne : ∀ h : AddAut (Fin 1 → ZMod 2), h (fun _ => 1) = (fun _ => 1) := fun h => by
        ext i; fin_cases i
        have h0 : h (fun _ => 1) ≠ 0 := fun hz => by
          have := h.injective (hz.trans (map_zero h).symm)
          exact one_ne_zero (congrFun this 0)
        by_contra h1
        apply h0; ext j; fin_cases j
        rcases zmod2_eq (h (fun _ => 1) 0) with hv | hv <;> simp_all
      ext x i; fin_cases i
      rcases zmod2_eq (x 0) with hx | hx
      · have : x = 0 := funext fun j => by fin_cases j; exact hx
        subst this; simp
      · have : x = (fun _ => 1) := funext fun j => by fin_cases j; exact hx
        subst this; rw [hne f, hne g]⟩
    haveI : Unique (AddAut (Fin 1 → ZMod 2)) :=
      { default := AddEquiv.refl _, uniq := fun f => Subsingleton.elim f _ }
    have : Fintype.card (AddAut (Fin 1 → ZMod 2)) = 1 := Fintype.card_unique
    omega
  · -- d = 2: card ≤ 3 * 2 = 6, card ≥ 1, so ¬ 9 ∣ card
    let V := Fin 2 → ZMod 2
    let e0 : V := Pi.single 0 1
    let e1 : V := Pi.single 1 1
    let T := {p : V × V // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1}
    let toT : AddAut V → T := fun f =>
      ⟨(f e0, f e1),
       fun h => by have := f.injective (h.trans (map_zero f).symm); exact one_ne_zero (congrFun this 0),
       fun h => by have := f.injective (h.trans (map_zero f).symm); exact one_ne_zero (congrFun this 1),
       fun h => by have := f.injective h; exact one_ne_zero (congrFun this 1)⟩
    have hinj : Function.Injective toT := fun f g h => by
      have h0 : f e0 = g e0 := congrArg (fun t : T => t.1.1) h
      have h1 : f e1 = g e1 := congrArg (fun t : T => t.1.2) h
      ext x i
      have hx : x = (Pi.single (0 : Fin 2) (x 0) : V) + (Pi.single (1 : Fin 2) (x 1) : V) := by
        ext j; fin_cases j
        · change x 0 = (Pi.single (0 : Fin 2) (x 0) : V) 0 + (Pi.single (1 : Fin 2) (x 1) : V) 0; simp
        · change x 1 = (Pi.single (0 : Fin 2) (x 0) : V) 1 + (Pi.single (1 : Fin 2) (x 1) : V) 1; simp
      rw [hx, map_add, map_add]
      have ha : f (Pi.single 0 (x 0)) = g (Pi.single 0 (x 0)) := by
        rcases zmod2_eq (x 0) with hx0 | hx0 <;> simp [hx0, e0] at h0 ⊢ <;> assumption
      have hb : f (Pi.single 1 (x 1)) = g (Pi.single 1 (x 1)) := by
        rcases zmod2_eq (x 1) with hx1 | hx1 <;> simp [hx1, e1] at h1 ⊢ <;> assumption
      rw [ha, hb]
    have hcardT : Fintype.card T ≤ 6 := by
      have : Fintype.card T = (Finset.univ.filter fun p : V × V => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1).card :=
        Fintype.card_subtype _
      rw [this, Finset.card_filter, Fintype.sum_prod_type]
      have hV : Fintype.card V = 4 := by simp [V, Fintype.card_fun, ZMod.card]
      apply le_of_eq
      calc ∑ u : V, ∑ v : V, (if u ≠ 0 ∧ v ≠ 0 ∧ v ≠ u then 1 else 0)
          = ∑ u ∈ Finset.univ.filter (· ≠ (0 : V)), (Finset.univ.filter fun v : V => v ≠ 0 ∧ v ≠ u).card := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs with hu
            · simp [hu, Finset.card_filter]
            · simp [hu]
        _ = ∑ _u ∈ Finset.univ.filter (· ≠ (0 : V)), 2 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
            have heq : Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ≠ u) =
                Finset.univ \ ({0, u} : Finset V) := by ext v; simp
            rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV,
              Finset.card_pair hu0.symm]
        _ = 6 := by
            rw [Finset.sum_const, smul_eq_mul]
            have : (Finset.univ.filter (· ≠ (0 : V))).card = 3 := by
              rw [show Finset.univ.filter (· ≠ (0 : V)) = Finset.univ \ {0} by ext v; simp,
                Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV]; simp
            rw [this]
    have hle : Fintype.card (AddAut V) ≤ 6 := (Fintype.card_le_of_injective toT hinj).trans hcardT
    have hpos : 0 < Fintype.card (AddAut V) := Fintype.card_pos_iff.mpr ⟨AddEquiv.refl V⟩
    intro hdvd; have := Nat.le_of_dvd hpos hdvd; omega
  · -- d = 3: exact card = 7 * 6 * 4 = 168, and ¬ 9 ∣ 168
    let V := Fin 3 → ZMod 2
    let e0 : V := Pi.single 0 1
    let e1 : V := Pi.single 1 1
    let e2 : V := Pi.single 2 1
    let good : V × V × V → Prop := fun t =>
      t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.1 ≠ t.1 ∧
      t.2.2 ≠ 0 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ≠ t.1 + t.2.1
    let T := {t : V × V × V // good t}
    have hz2 : ∀ x : V, x + x = 0 := fun x => funext fun i => zmod2_add_self (x i)
    have hadd_smul : ∀ (c₁ c₂ : ZMod 2) (v : V), (c₁ + c₂).val • v = c₁.val • v + c₂.val • v := by
      intro c₁ c₂ v; rcases zmod2_eq c₁ with rfl | rfl <;> rcases zmod2_eq c₂ with rfl | rfl <;> simp [hz2, zmod2_add_self]
    let toT : AddAut V → T := fun f =>
      ⟨(f e0, f e1, f e2), by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact one_ne_zero (congrFun (f.injective (h.trans (map_zero f).symm)) 0)
        · intro h; exact one_ne_zero (congrFun (f.injective (h.trans (map_zero f).symm)) 1)
        · intro h; exact one_ne_zero (congrFun (f.injective h) 1)
        · intro h; exact one_ne_zero (congrFun (f.injective (h.trans (map_zero f).symm)) 2)
        · intro h; exact one_ne_zero (congrFun (f.injective h) 2)
        · intro h; exact one_ne_zero (congrFun (f.injective h) 2)
        · intro h; rw [← map_add] at h
          have := congrFun (f.injective h) 2
          simp only [e0, e1, e2, Pi.add_apply, Pi.single_apply] at this
          revert this; decide⟩
    let ofT : T → AddAut V := fun ⟨⟨v0, v1, v2⟩, hg⟩ =>
      let hom : V →+ V :=
        { toFun := fun x => (x 0).val • v0 + (x 1).val • v1 + (x 2).val • v2
          map_zero' := by
            change (0 : ZMod 2).val • v0 + (0 : ZMod 2).val • v1 + (0 : ZMod 2).val • v2 = 0
            simp
          map_add' := fun x y => by
            change (x 0 + y 0).val • v0 + (x 1 + y 1).val • v1 + (x 2 + y 2).val • v2 = _
            simp only [hadd_smul]; abel }
      have hinj : Function.Injective hom := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        rcases hg with ⟨h0, h1, h10, h2, h20, h21, h201⟩
        change (x 0).val • v0 + (x 1).val • v1 + (x 2).val • v2 = 0 at hx
        have heq_of_sum : ∀ a b : V, a + b = 0 → a = b := fun a b hab => by
          have := congrArg (· + b) hab; simpa [add_assoc, hz2] using this
        rcases zmod2_eq (x 0) with hx0 | hx0 <;> rcases zmod2_eq (x 1) with hx1 | hx1 <;> rcases zmod2_eq (x 2) with hx2 | hx2 <;>
          simp only [hx0, hx1, hx2, ZMod.val_zero, ZMod.val_one, zero_smul, one_smul, zero_add, add_zero] at hx
        · ext i; fin_cases i <;> assumption
        · exact absurd hx h2
        · exact absurd hx h1
        · exact absurd (heq_of_sum v1 v2 hx).symm h21
        · exact absurd hx h0
        · exact absurd (heq_of_sum v0 v2 hx).symm h20
        · exact absurd (heq_of_sum v0 v1 hx).symm h10
        · exact absurd (heq_of_sum (v0 + v1) v2 hx).symm h201
      AddEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, rfl⟩)
    have hbij : Function.Bijective toT := by
      refine ⟨fun f g h => ?_, fun t => ⟨ofT t, ?_⟩⟩
      · have h0 : f e0 = g e0 := congrArg (fun t : T => t.1.1) h
        have h1 : f e1 = g e1 := congrArg (fun t : T => t.1.2.1) h
        have h2 : f e2 = g e2 := congrArg (fun t : T => t.1.2.2) h
        ext x i
        have hx : x = (Pi.single (0 : Fin 3) (x 0) : V) + (Pi.single (1 : Fin 3) (x 1) : V) + (Pi.single (2 : Fin 3) (x 2) : V) := by
          ext j; fin_cases j
          · change x 0 = (Pi.single (0 : Fin 3) (x 0) : V) 0 + (Pi.single (1 : Fin 3) (x 1) : V) 0 + (Pi.single (2 : Fin 3) (x 2) : V) 0; simp
          · change x 1 = (Pi.single (0 : Fin 3) (x 0) : V) 1 + (Pi.single (1 : Fin 3) (x 1) : V) 1 + (Pi.single (2 : Fin 3) (x 2) : V) 1; simp
          · change x 2 = (Pi.single (0 : Fin 3) (x 0) : V) 2 + (Pi.single (1 : Fin 3) (x 1) : V) 2 + (Pi.single (2 : Fin 3) (x 2) : V) 2; simp
        rw [hx, map_add, map_add, map_add, map_add]
        have ha : f (Pi.single 0 (x 0)) = g (Pi.single 0 (x 0)) := by
          rcases zmod2_eq (x 0) with hx0 | hx0 <;> simp [hx0, e0] at h0 ⊢ <;> assumption
        have hb : f (Pi.single 1 (x 1)) = g (Pi.single 1 (x 1)) := by
          rcases zmod2_eq (x 1) with hx1 | hx1 <;> simp [hx1, e1] at h1 ⊢ <;> assumption
        have hc : f (Pi.single 2 (x 2)) = g (Pi.single 2 (x 2)) := by
          rcases zmod2_eq (x 2) with hx2 | hx2 <;> simp [hx2, e2] at h2 ⊢ <;> assumption
        rw [ha, hb, hc]
      · rcases t with ⟨⟨v0, v1, v2⟩, hg⟩
        apply Subtype.ext
        change ((e0 0).val • v0 + (e0 1).val • v1 + (e0 2).val • v2,
                (e1 0).val • v0 + (e1 1).val • v1 + (e1 2).val • v2,
                (e2 0).val • v0 + (e2 1).val • v1 + (e2 2).val • v2) = (v0, v1, v2)
        have he : e0 0 = 1 ∧ e0 1 = 0 ∧ e0 2 = 0 ∧ e1 0 = 0 ∧ e1 1 = 1 ∧ e1 2 = 0 ∧
            e2 0 = 0 ∧ e2 1 = 0 ∧ e2 2 = 1 := by decide
        rcases he with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
        simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    have hV : Fintype.card V = 8 := by simp [V, Fintype.card_fun, ZMod.card]
    have hcardT : Fintype.card T = 168 := by
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ u v : V, u ≠ 0 → v ≠ 0 → v ≠ u →
          (∑ w : V, if good (u, v, w) then 1 else 0) = 4 := by
        intro u v hu hv hvu
        have heq : (Finset.univ.filter fun w : V => good (u, v, w)) =
            Finset.univ \ ({0, u, v, u + v} : Finset V) := by
          ext w; simp [good, hu, hv, hvu, and_assoc]
        rw [← Finset.card_filter, heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV]
        have huv0 : u + v ≠ 0 := fun h => by
          have := congrArg (· + v) h; simp [add_assoc, hz2] at this; exact hvu this.symm
        have huvu : u + v ≠ u := fun h => by
          have := congrArg (u + ·) h; simp [← add_assoc, hz2] at this; exact hv this
        have huvv : u + v ≠ v := fun h => by
          have := congrArg (· + v) h; simp [add_assoc, hz2] at this; exact hu this
        have hc4 : ({0, u, v, u + v} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hu.symm, hv.symm, huv0.symm]),
              Finset.card_insert_of_notMem (by simp [hvu.symm, huvu.symm]),
              Finset.card_pair huvv.symm]
        rw [hc4]
      have hmid : ∀ u : V, u ≠ 0 →
          (∑ v : V, ∑ w : V, if good (u, v, w) then 1 else 0) = 24 := by
        intro u hu
        have hsplit : (∑ v : V, ∑ w : V, if good (u, v, w) then 1 else 0) =
            ∑ v ∈ Finset.univ \ ({0, u} : Finset V), 4 := by
          rw [← Finset.sum_filter_of_ne (p := fun v : V => v ≠ 0 ∧ v ≠ u)]
          · rw [show Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ≠ u) = Finset.univ \ {0, u} by ext v; simp]
            refine Finset.sum_congr rfl fun v hv => by
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
                true_and, not_or] at hv
              exact hinner u v hu hv.1 hv.2
          · intro v _ hne; by_contra h; apply hne
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [if_neg]; intro hg; exact h ⟨hg.2.1, hg.2.2.1⟩
        rw [hsplit, Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, hV, Finset.card_pair hu.symm]
      have hout : (∑ u : V, ∑ v : V, ∑ w : V, if good (u, v, w) then 1 else 0) =
          ∑ u ∈ Finset.univ \ ({0} : Finset V), 24 := by
        rw [← Finset.sum_filter_of_ne (p := fun u : V => u ≠ 0)]
        · rw [show Finset.univ.filter (· ≠ (0 : V)) = Finset.univ \ {0} by ext u; simp]
          refine Finset.sum_congr rfl fun u hu => hmid u (by simpa using hu)
        · intro u _ hne; by_contra hu0; subst hu0; apply hne
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
          simp [good]
      rw [hout, Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, hV]
      simp
    rw [Fintype.card_of_bijective hbij, hcardT]
    decide

private lemma unique_nontrivial_semidirect_zmod3 {P : Type*} [Group P] [Finite P] {a : ℕ}
    (hP : Nat.card P = 2 ^ a) (ha : a ≤ 4) (hnotElem : a ≤ 3 ∨ ¬ ∀ x : P, x * x = 1)
    (α β : Multiplicative (ZMod 3) →* MulAut P) (hα : α ≠ 1) (hβ : β ≠ 1) :
    Nonempty (P ⋊[α] Multiplicative (ZMod 3) ≃* P ⋊[β] Multiplicative (ZMod 3)) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  obtain ⟨π, hπker⟩ := ker_frattini_isPGroup (p := 2) (e := a) hP
  have hQelem := elem_abelian_frattini_quot (p := 2) (e := a) hP
  have hQdvd : Nat.card (P ⧸ frattini P) ∣ 2 ^ a := by
    have hmul := Subgroup.card_mul_index (frattini P)
    rw [hP, Subgroup.index_eq_card] at hmul
    exact ⟨Nat.card (frattini P), by linarith⟩
  obtain ⟨d, hda, hQd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hQdvd
  have hd3 : d ≤ 3 := by
    rcases hnotElem with h3 | hne
    · omega
    · by_contra hgt
      have hdeq : d = a := by omega
      have hΦ1 : Nat.card (frattini P) = 1 := by
        have hmul := Subgroup.card_mul_index (frattini P)
        rw [hP, Subgroup.index_eq_card, hQd, hdeq] at hmul
        have hpos : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
        nlinarith
      apply hne; intro x
      have hq : (QuotientGroup.mk x : P ⧸ frattini P) * QuotientGroup.mk x = 1 := by
        simpa [sq] using hQelem.1 (QuotientGroup.mk x)
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hq
      haveI : Subsingleton (frattini P) := subsingleton_of_natCard_le_one (by omega)
      exact congrArg Subtype.val (Subsingleton.elim (⟨x * x, hq⟩ : frattini P) 1)
  obtain ⟨eQ⟩ := elem_abelian_mulEquiv_pi_zmod2 hQd (fun x => by simpa [sq] using hQelem.1 x)
  have hAutQ : ¬ (9 ∣ Nat.card (MulAut (P ⧸ frattini P))) := by
    have heq : MulAut (P ⧸ frattini P) ≃ AddAut (Fin d → ZMod 2) :=
      { toFun := fun f =>
          { toFun := fun v i => Multiplicative.toAdd (eQ (f (eQ.symm fun j => Multiplicative.ofAdd (v j))) i)
            invFun := fun v i => Multiplicative.toAdd (eQ (f.symm (eQ.symm fun j => Multiplicative.ofAdd (v j))) i)
            left_inv := fun v => by ext i; simp
            right_inv := fun v => by ext i; simp
            map_add' := fun u v => by
              ext i
              have h1 : (fun j => Multiplicative.ofAdd ((u + v) j)) =
                  (fun j => Multiplicative.ofAdd (u j)) * (fun j => Multiplicative.ofAdd (v j)) := rfl
              rw [h1, map_mul, map_mul, map_mul]; rfl }
        invFun := fun g =>
          { toFun := fun x => eQ.symm (fun i => Multiplicative.ofAdd (g (fun j => Multiplicative.toAdd (eQ x j)) i))
            invFun := fun x => eQ.symm (fun i => Multiplicative.ofAdd (g.symm (fun j => Multiplicative.toAdd (eQ x j)) i))
            left_inv := fun x => by simp
            right_inv := fun x => by simp
            map_mul' := fun x y => by
              rw [← map_mul]; congr 1; ext i
              have : (fun j => Multiplicative.toAdd (eQ (x * y) j)) =
                  (fun j => Multiplicative.toAdd (eQ x j)) + (fun j => Multiplicative.toAdd (eQ y j)) := by
                ext j; rw [map_mul]; rfl
              rw [this, map_add]; rfl }
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext v i; simp }
    rw [Nat.card_congr heq]
    exact not_nine_dvd_card_addAut_zmod2 hd3
  have hker_not3 : ¬ (3 ∣ Nat.card π.ker) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hπker
    rw [hk]; intro h
    have := Nat.prime_three.dvd_of_dvd_pow h; omega
  have hnot9 : ¬ (9 ∣ Nat.card (MulAut P)) := by
    have hmul : Nat.card (MulAut P) = Nat.card π.ker * Nat.card π.range := by
      have h1 := Subgroup.card_mul_index π.ker
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv] at h1
      exact h1.symm
    intro h9; rw [hmul] at h9
    have hcop : Nat.Coprime 9 (Nat.card π.ker) := by
      have h3c : Nat.Coprime 3 (Nat.card π.ker) :=
        Nat.prime_three.coprime_iff_not_dvd.mpr hker_not3
      simpa using h3c.pow_left 2
    have h9r : 9 ∣ Nat.card π.range := hcop.dvd_of_dvd_mul_left h9
    exact hAutQ (h9r.trans (Subgroup.card_subgroup_dvd_card π.range))
  have range_card3 : ∀ γ : Multiplicative (ZMod 3) →* MulAut P, γ ≠ 1 → Nat.card γ.range = 3 := by
    intro γ hγ
    have hdvd : Nat.card γ.range ∣ 3 := by
      have h1 := Subgroup.card_mul_index γ.ker
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange γ).toEquiv] at h1
      rw [Nat.card_eq_fintype_card (α := Multiplicative (ZMod 3))] at h1
      have hc3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := card_mult_zmod 3
      rw [hc3] at h1
      exact ⟨Nat.card γ.ker, by linarith⟩
    have hne1 : Nat.card γ.range ≠ 1 := fun h1 => by
      haveI : Subsingleton γ.range := subsingleton_of_natCard_le_one (by omega)
      apply hγ; apply MonoidHom.ext; intro x
      exact congrArg Subtype.val (Subsingleton.elim (⟨γ x, x, rfl⟩ : γ.range) 1)
    exact ((Nat.prime_three.dvd_iff_eq hne1).mp hdvd).symm
  have mkSyl : ∀ (γ : Multiplicative (ZMod 3) →* MulAut P), γ ≠ 1 →
      { s : Sylow 3 (MulAut P) // (s : Subgroup (MulAut P)) = γ.range } := fun γ hγ => by
    have hcard : Nat.card γ.range = 3 := range_card3 γ hγ
    have hpg : IsPGroup 3 γ.range := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hcard)
    refine ⟨{
      toSubgroup := γ.range
      isPGroup' := hpg
      is_maximal' := fun {Q} hQ hle => by
        obtain ⟨m, hm⟩ := hQ.exists_card_eq
        have h3Q : 3 ∣ Nat.card Q := by rw [← hcard]; exact Subgroup.card_dvd_of_le hle
        have hQdvd : Nat.card Q ∣ Nat.card (MulAut P) := Subgroup.card_subgroup_dvd_card Q
        have hm_eq : m = 1 := by
          rcases m with _ | m
          · rw [hm, pow_zero] at h3Q; omega
          · rcases m with _ | m
            · rfl
            · exfalso; apply hnot9
              have h9 : 9 ∣ 3 ^ (m + 2) := ⟨3 ^ m, by ring⟩
              rw [← hm] at h9; exact h9.trans hQdvd
        have hQ3 : Nat.card Q = 3 := by rw [hm, hm_eq, pow_one]
        exact (sg_eq_of_le_card hle (by omega)).symm
    }, rfl⟩
  let sα := mkSyl α hα
  let sβ := mkSyl β hβ
  obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (MulAut P) sα.1 sβ.1
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  have hgg : Multiplicative.toAdd (g * g) = 2 := by rw [toAdd_mul]; exact zmod3_one_add_one
  have hginv : Multiplicative.toAdd g⁻¹ = 2 := by rw [toAdd_inv]; exact zmod3_neg_one
  have hmem : τ * α g * τ⁻¹ ∈ β.range := by
    have h1 : α g ∈ (sα.1 : Subgroup (MulAut P)) := by rw [sα.2]; exact ⟨g, rfl⟩
    have h2 : τ * α g * τ⁻¹ ∈ ((τ • sα.1 : Sylow 3 (MulAut P)) : Subgroup (MulAut P)) := by
      rw [mem_sylow_smul]; exact ⟨α g, h1, rfl⟩
    rw [hτ, sβ.2] at h2; exact h2
  rcases hmem with ⟨c, hc⟩
  have hαg_ne1 : α g ≠ 1 := fun h1 => by
    apply hα; apply MonoidHom.ext; intro x
    rcases zmod3_eq (Multiplicative.toAdd x) with h0 | h1' | h2'
    · have : x = 1 := Multiplicative.toAdd.injective h0; subst this; simp
    · have : x = g := Multiplicative.toAdd.injective h1'; subst this; exact h1
    · have : x = g * g := Multiplicative.toAdd.injective (h2'.trans hgg.symm)
      subst this; simp [map_mul, h1]
  have hcases : Multiplicative.toAdd c = 0 ∨ Multiplicative.toAdd c = 1 ∨ Multiplicative.toAdd c = 2 := by
    exact zmod3_eq (Multiplicative.toAdd c)
  rcases hcases with hc0 | hc1 | hc2
  · exfalso
    have : c = 1 := Multiplicative.toAdd.injective hc0; subst this
    simp only [map_one] at hc
    apply hαg_ne1
    calc α g = τ⁻¹ * (τ * α g * τ⁻¹) * τ := by group
      _ = τ⁻¹ * 1 * τ := by rw [← hc]
      _ = 1 := by group
  · have hcg : c = g := Multiplicative.toAdd.injective hc1; subst hcg
    have hconj : ∀ k : Multiplicative (ZMod 3), τ * α k * τ⁻¹ = β k := by
      intro k
      have hk : Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 ∨ Multiplicative.toAdd k = 2 := by
        exact zmod3_eq (Multiplicative.toAdd k)
      rcases hk with h0 | h1 | h2
      · have : k = 1 := Multiplicative.toAdd.injective h0; subst this; simp
      · have : k = g := Multiplicative.toAdd.injective h1; subst this; exact hc.symm
      · have : k = g * g := Multiplicative.toAdd.injective (h2.trans hgg.symm)
        subst this
        calc τ * α (g * g) * τ⁻¹ = (τ * α g * τ⁻¹) * (τ * α g * τ⁻¹) := by rw [map_mul]; group
          _ = β g * β g := by rw [hc]
          _ = β (g * g) := (map_mul β g g).symm
    refine ⟨semidirect_congr τ (MulEquiv.refl _) fun k p => ?_⟩
    have := congrArg (fun f : MulAut P => f (τ p)) (hconj k)
    simpa [MulAut.mul_apply] using this
  · have hcg : c = g⁻¹ := Multiplicative.toAdd.injective (hc2.trans hginv.symm); subst hcg
    have hconj : ∀ k : Multiplicative (ZMod 3), τ * α k * τ⁻¹ = β k⁻¹ := by
      intro k
      have hk : Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 ∨ Multiplicative.toAdd k = 2 := by
        exact zmod3_eq (Multiplicative.toAdd k)
      rcases hk with h0 | h1 | h2
      · have : k = 1 := Multiplicative.toAdd.injective h0; subst this; simp
      · have : k = g := Multiplicative.toAdd.injective h1; subst this; exact hc.symm
      · have : k = g * g := Multiplicative.toAdd.injective (h2.trans hgg.symm)
        subst this
        calc τ * α (g * g) * τ⁻¹ = (τ * α g * τ⁻¹) * (τ * α g * τ⁻¹) := by rw [map_mul]; group
          _ = β g⁻¹ * β g⁻¹ := by rw [hc]
          _ = β (g * g)⁻¹ := by rw [← map_mul, mul_inv_rev]
    refine ⟨semidirect_congr τ negAut3 fun k p => ?_⟩
    have := congrArg (fun f : MulAut P => f (τ p)) (hconj k)
    simpa [MulAut.mul_apply, negAut3] using this

/-! ### Exactly 2 conjugacy classes of order-3 automorphisms of `F_2^4` -/

private def canT211 : AddAut (Fin 4 → ZMod 2) where
  toFun c := ![c 1, c 0 + c 1, c 2, c 3]
  invFun c := ![c 0 + c 1, c 0, c 2, c 3]
  left_inv c := by
    ext i; fin_cases i <;> simp
    have : ∀ u : ZMod 2, u + u = 0 := fun u => by fin_cases u <;> rfl
    rw [add_left_comm, this, add_zero]
  right_inv c := by
    ext i; fin_cases i <;> simp
    have : ∀ u : ZMod 2, u + u = 0 := fun u => by fin_cases u <;> rfl
    rw [add_comm (c 0) (c 1), add_assoc, this, add_zero]
  map_add' c d := by ext i; fin_cases i <;> simp <;> ring

private def canT22 : AddAut (Fin 4 → ZMod 2) where
  toFun c := ![c 1, c 0 + c 1, c 3, c 2 + c 3]
  invFun c := ![c 0 + c 1, c 0, c 2 + c 3, c 2]
  left_inv c := by
    have hz : ∀ u : ZMod 2, u + u = 0 := fun u => by fin_cases u <;> rfl
    ext i; fin_cases i <;> simp <;> rw [add_left_comm, hz, add_zero]
  right_inv c := by
    have hz : ∀ u : ZMod 2, u + u = 0 := fun u => by fin_cases u <;> rfl
    ext i; fin_cases i <;> simp
    · rw [add_comm (c 0) (c 1), add_assoc, hz, add_zero]
    · rw [add_comm (c 2) (c 3), add_assoc, hz, add_zero]
  map_add' c d := by ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 800000 in
private lemma order3_addAut_f2_4_conj (T : AddAut (Fin 4 → ZMod 2))
    (hTne : ∃ x, T x ≠ x) (hT3x : ∀ x, T (T (T x)) = x) :
    (∃ σ : AddAut (Fin 4 → ZMod 2), ∀ c, T (σ c) = σ (canT211 c)) ∨
    (∃ σ : AddAut (Fin 4 → ZMod 2), ∀ c, T (σ c) = σ (canT22 c)) := by
  classical
  let V := Fin 4 → ZMod 2
  have hz2 : ∀ x : V, x + x = 0 := fun x => funext fun i => zmod2_add_self (x i)
  have hadd_smul : ∀ (a b : ZMod 2) (v : V), (a + b).val • v = a.val • v + b.val • v := by
    intro a b v; rcases zmod2_eq a with rfl | rfl <;> rcases zmod2_eq b with rfl | rfl <;> simp [hz2, zmod2_add_self]
  let Fix : AddSubgroup V :=
    { carrier := {x | T x = x}
      zero_mem' := map_zero T
      add_mem' := fun hx hy => by show T (_ + _) = _; rw [map_add, hx, hy]
      neg_mem' := fun hx => by show T (-_) = _; rw [map_neg, hx] }
  let K : AddSubgroup V :=
    { carrier := {x | x + T x + T (T x) = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        show (x + y) + T (x + y) + T (T (x + y)) = 0
        simp only [map_add]
        calc (x + y) + (T x + T y) + (T (T x) + T (T y))
            = (x + T x + T (T x)) + (y + T y + T (T y)) := by abel
          _ = 0 := by rw [hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        show -x + T (-x) + T (T (-x)) = 0
        simp only [map_neg]
        calc -x + -T x + -T (T x) = -(x + T x + T (T x)) := by abel
          _ = 0 := by rw [hx, neg_zero] }
  have hdisj : ∀ x : V, x ∈ Fix → x ∈ K → x = 0 := fun x hf hk => by
    change T x = x at hf
    change x + T x + T (T x) = 0 at hk
    rw [hf, hf, hz2, zero_add] at hk; exact hk
  let hsplit : AddEquiv (Fix × K) V :=
    let hom : Fix × K →+ V :=
      { toFun := fun p => p.1.1 + p.2.1
        map_zero' := by simp
        map_add' := fun p q => by simp; abel }
    have hinj : Function.Injective hom := by
      rw [injective_iff_map_eq_zero]; rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      change a + b = 0 at hab
      have hba : a = b := by
        have := congrArg (· + b) hab; simpa [add_assoc, hz2] using this
      have ha0 : a = 0 := hdisj a ha (hba ▸ hb)
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext (hba ▸ ha0))
    have hsurj : Function.Surjective hom := fun x => by
      let p1 := x + T x + T (T x)
      let p2 := T x + T (T x)
      have hp1 : p1 ∈ Fix := by
        show T (x + T x + T (T x)) = x + T x + T (T x)
        simp only [map_add, hT3x]; abel
      have hp2 : p2 ∈ K := by
        show (T x + T (T x)) + T (T x + T (T x)) + T (T (T x + T (T x))) = 0
        simp only [map_add, hT3x]
        calc (T x + T (T x)) + (T (T x) + x) + (x + T x)
            = (T x + T x) + (T (T x) + T (T x)) + (x + x) := by abel
          _ = 0 := by simp [hz2]
      refine ⟨(⟨p1, hp1⟩, ⟨p2, hp2⟩), ?_⟩
      change (x + T x + T (T x)) + (T x + T (T x)) = x
      rw [add_assoc, add_assoc, ← add_assoc (T x) (T (T x)), hz2, add_zero]
    AddEquiv.ofBijective hom ⟨hinj, hsurj⟩
  have hVcard : Nat.card V = 16 := by
    rw [Nat.card_eq_fintype_card]; simp [V, Fintype.card_fun, ZMod.card]
  have hprod : Nat.card Fix * Nat.card K = 16 := by
    rw [← Nat.card_prod, Nat.card_congr hsplit.toEquiv, hVcard]
  have hKne1 : Nat.card K ≠ 1 := fun hK1 => by
    haveI : Subsingleton K := subsingleton_of_natCard_le_one (by omega)
    rcases hTne with ⟨x, hTx⟩; apply hTx
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hxy⟩ := hsplit.surjective x
    have hb0 : b = 0 := congrArg Subtype.val (Subsingleton.elim ⟨b, hb⟩ 0)
    have hxa : x = a := by rw [← hxy]; change a + b = a; rw [hb0, add_zero]
    rw [hxa]; exact ha
  -- T acts on K with fixed points = {0}, so |K| ≡ 1 [MOD 3]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hTK : ∀ x ∈ K, T x ∈ K := fun x hx => by
    change x + T x + T (T x) = 0 at hx
    show T x + T (T x) + T (T (T x)) = 0
    rw [hT3x]; simpa [add_comm, add_left_comm, add_assoc] using hx
  have hH3 : IsPGroup 3 (Multiplicative (ZMod 3)) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_eq_fintype_card, card_mult_zmod])
  let stepK : K → K := fun x => ⟨T x.1, hTK x.1 x.2⟩
  have hstep3 : ∀ x : K, stepK (stepK (stepK x)) = x := fun x => Subtype.ext (hT3x x.1)
  let actC3 : Multiplicative (ZMod 3) → K → K := fun c x =>
    match (Multiplicative.toAdd c).val with
    | 0 => x
    | 1 => stepK x
    | _ => stepK (stepK x)
  letI : MulAction (Multiplicative (ZMod 3)) K :=
    { smul := actC3
      one_smul := fun _ => rfl
      mul_smul := fun a b x => by
        change actC3 (a * b) x = actC3 a (actC3 b x)
        dsimp only [actC3]
        rw [toAdd_mul]
        generalize Multiplicative.toAdd a = ua
        generalize Multiplicative.toAdd b = ub
        rcases zmod3_eq ua with rfl | rfl | rfl <;>
        rcases zmod3_eq ub with rfl | rfl | rfl <;>
          first | rfl | exact (hstep3 x).symm | exact congrArg stepK (hstep3 x).symm }
  have hfixK : Nat.card (MulAction.fixedPoints (Multiplicative (ZMod 3)) K) = 1 := by
    haveI : Unique (MulAction.fixedPoints (Multiplicative (ZMod 3)) K) :=
      { default := ⟨0, fun c => by
          change actC3 c 0 = 0
          dsimp only [actC3]
          generalize Multiplicative.toAdd c = uc
          rcases zmod3_eq uc with rfl | rfl | rfl
          · rfl
          · exact Subtype.ext (map_zero T)
          · exact Subtype.ext (show T (T 0) = 0 by simp)⟩
        uniq := fun ⟨⟨x, hxK⟩, hxfix⟩ => Subtype.ext (Subtype.ext (by
          have hTx : T x = x := congrArg Subtype.val (hxfix (Multiplicative.ofAdd (1 : ZMod 3)))
          exact hdisj x hTx hxK)) }
    exact Nat.card_unique
  have hKmod : Nat.card K ≡ 1 [MOD 3] := hfixK ▸ hH3.card_modEq_card_fixedPoints K
  have hKdvd : Nat.card K ∣ 2 ^ 4 := ⟨Nat.card Fix, by linarith⟩
  have hKcases : Nat.card K = 4 ∨ Nat.card K = 16 := by
    obtain ⟨m, hm4, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKdvd
    interval_cases m <;> simp_all [Nat.ModEq]
  have hT2_in_K : ∀ u ∈ K, T (T u) = u + T u := fun u hu => by
    change u + T u + T (T u) = 0 at hu
    have := congrArg (· + T (T u)) hu
    simpa [add_assoc, hz2] using this.symm
  have hplane_indep : ∀ u ∈ K, u ≠ 0 → ∀ a b : ZMod 2, a.val • u + b.val • T u = 0 → a = 0 ∧ b = 0 := by
    intro u hu hu0 a b hab
    rcases zmod2_eq a with rfl | rfl <;> rcases zmod2_eq b with rfl | rfl <;>
      simp only [zmod2_val_zero, zmod2_val_one, zero_smul, one_smul, zero_add, add_zero] at hab
    · exact ⟨rfl, rfl⟩
    · exfalso; exact hu0 (T.injective (hab.trans (map_zero T).symm))
    · exact absurd hab hu0
    · exfalso
      have hTu : T u = u := by
        have := congrArg (· + T u) hab; simpa [add_assoc, hz2] using this.symm
      exact hu0 (hdisj u hTu hu)
  rcases hKcases with hK4 | hK16
  · left
    have hF4 : Nat.card Fix = 4 := by nlinarith
    haveI : Fintype K := Fintype.ofFinite K
    haveI : Fintype Fix := Fintype.ofFinite Fix
    have ⟨⟨u, huK⟩, hu0⟩ : ∃ x : K, x ≠ 0 := by
      haveI : Nontrivial K := nontrivial_of_one_lt_natCard (by omega)
      exact exists_ne 0
    have hu_ne : u ≠ 0 := fun h => hu0 (Subtype.ext h)
    have ⟨⟨f1, hf1⟩, hf10⟩ : ∃ x : Fix, x ≠ 0 := by
      haveI : Nontrivial Fix := nontrivial_of_one_lt_natCard (by omega)
      exact exists_ne 0
    have hf1_ne : f1 ≠ 0 := fun h => hf10 (Subtype.ext h)
    have ⟨⟨f2, hf2⟩, hf2_not⟩ : ∃ x : Fix, x ≠ 0 ∧ x ≠ ⟨f1, hf1⟩ := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset Fix) ⊆ {0, ⟨f1, hf1⟩} := fun x _ => by
        by_cases hx : x = 0; · simp [hx]
        · simp [hall x hx]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hF4] at hle
      have := Finset.card_le_two (a := (0 : Fix)) (b := ⟨f1, hf1⟩); omega
    have hf2_ne0 : f2 ≠ 0 := fun h => hf2_not.1 (Subtype.ext h)
    have hf2_ne1 : f2 ≠ f1 := fun h => hf2_not.2 (Subtype.ext h)
    let hom : V →+ V :=
      { toFun := fun c => (c 0).val • u + (c 1).val • T u + (c 2).val • f1 + (c 3).val • f2
        map_zero' := by
          change (0 : ZMod 2).val • u + (0 : ZMod 2).val • T u + (0 : ZMod 2).val • f1 + (0 : ZMod 2).val • f2 = 0
          simp
        map_add' := fun c d => by
          change (c 0 + d 0).val • u + (c 1 + d 1).val • T u + (c 2 + d 2).val • f1 + (c 3 + d 3).val • f2 = _
          simp only [hadd_smul]; abel }
    have hinj : Function.Injective hom := by
      rw [injective_iff_map_eq_zero]; intro c hc
      change (c 0).val • u + (c 1).val • T u + (c 2).val • f1 + (c 3).val • f2 = 0 at hc
      have hKmem : (c 0).val • u + (c 1).val • T u ∈ K :=
        K.add_mem (nsmul_mem huK _) (nsmul_mem (hTK u huK) _)
      have hFmem : (c 2).val • f1 + (c 3).val • f2 ∈ Fix :=
        Fix.add_mem (nsmul_mem hf1 _) (nsmul_mem hf2 _)
      have hsum : ((c 2).val • f1 + (c 3).val • f2) + ((c 0).val • u + (c 1).val • T u) = 0 := by
        simpa [add_assoc, add_comm, add_left_comm] using hc
      have heq : (c 2).val • f1 + (c 3).val • f2 = (c 0).val • u + (c 1).val • T u := by
        have := congrArg (· + ((c 0).val • u + (c 1).val • T u)) hsum
        simpa [add_assoc, hz2] using this
      have hF0 : (c 2).val • f1 + (c 3).val • f2 = 0 := hdisj _ hFmem (heq ▸ hKmem)
      have hK0 : (c 0).val • u + (c 1).val • T u = 0 := heq.symm.trans hF0
      have ⟨hc0, hc1⟩ := hplane_indep u huK hu_ne (c 0) (c 1) hK0
      have ⟨hc2, hc3⟩ : c 2 = 0 ∧ c 3 = 0 := by
        rcases zmod2_eq (c 2) with h2 | h2 <;> rcases zmod2_eq (c 3) with h3 | h3 <;>
          simp only [h2, h3, zmod2_val_zero, zmod2_val_one, zero_smul, one_smul, zero_add, add_zero] at hF0
        · exact ⟨h2, h3⟩
        · exact absurd hF0 hf2_ne0
        · exact absurd hF0 hf1_ne
        · exfalso; have := congrArg (· + f2) hF0; simp [add_assoc, hz2] at this; exact hf2_ne1 this.symm
      ext i; fin_cases i <;> assumption
    let σ := AddEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, rfl⟩)
    refine ⟨σ, fun c => ?_⟩
    change T ((c 0).val • u + (c 1).val • T u + (c 2).val • f1 + (c 3).val • f2) =
      (c 1).val • u + (c 0 + c 1).val • T u + (c 2).val • f1 + (c 3).val • f2
    have hTf1 : T f1 = f1 := hf1
    have hTf2 : T f2 = f2 := hf2
    simp only [map_add, map_nsmul, hT2_in_K u huK, hTf1, hTf2, hadd_smul, smul_add]
    abel
  · right
    haveI : Fintype K := Fintype.ofFinite K
    have ⟨⟨u1, hu1K⟩, hu10⟩ : ∃ x : K, x ≠ 0 := by
      haveI : Nontrivial K := nontrivial_of_one_lt_natCard (by omega)
      exact exists_ne 0
    have hu1_ne : u1 ≠ 0 := fun h => hu10 (Subtype.ext h)
    let W1 : Finset V := {0, u1, T u1, u1 + T u1}
    have ⟨⟨u2, hu2K⟩, hu2_not⟩ : ∃ x : K, x.1 ∉ W1 := by
      by_contra hall; push Not at hall
      have hle : Fintype.card K ≤ W1.card := by
        refine Fintype.card_le_of_injective (fun x : K => (⟨x.1, hall x⟩ : {v // v ∈ W1}))
          (fun a b h => Subtype.ext (congrArg (fun p : {v // v ∈ W1} => p.1) h)) |>.trans (by simp)
      have hW1 : W1.card ≤ 4 := by
        have h1 := Finset.card_insert_le (0 : V) {u1, T u1, u1 + T u1}
        have h2 := Finset.card_insert_le u1 {T u1, u1 + T u1}
        have h3 := Finset.card_le_two (a := T u1) (b := u1 + T u1)
        change ({0, u1, T u1, u1 + T u1} : Finset V).card ≤ 4; omega
      rw [← Nat.card_eq_fintype_card, hK16] at hle; omega
    have hW1_inv : ∀ w ∈ W1, T w ∈ W1 := fun w hw => by
      simp only [W1, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · simp
      · right; right; left; rfl
      · right; right; right; exact hT2_in_K u1 hu1K
      · right; left; rw [map_add, hT2_in_K u1 hu1K, add_comm u1 (T u1), ← add_assoc, hz2, zero_add]
    have hu2_ne : u2 ≠ 0 := fun h => hu2_not (by simp [W1, h])
    have hW_disj : ∀ a b : ZMod 2, a.val • u2 + b.val • T u2 ∈ W1 → a = 0 ∧ b = 0 := by
      intro a b hab
      rcases zmod2_eq a with rfl | rfl <;> rcases zmod2_eq b with rfl | rfl <;>
        simp only [zmod2_val_zero, zmod2_val_one, zero_smul, one_smul, zero_add, add_zero] at hab
      · exact ⟨rfl, rfl⟩
      · exfalso; apply hu2_not; have := hW1_inv _ (hW1_inv _ hab); rwa [hT3x] at this
      · exact absurd hab hu2_not
      · exfalso; apply hu2_not
        rw [← hT2_in_K u2 hu2K] at hab
        have := hW1_inv _ hab; rwa [hT3x] at this
    let hom : V →+ V :=
      { toFun := fun c => (c 0).val • u1 + (c 1).val • T u1 + (c 2).val • u2 + (c 3).val • T u2
        map_zero' := by
          change (0 : ZMod 2).val • u1 + (0 : ZMod 2).val • T u1 + (0 : ZMod 2).val • u2 + (0 : ZMod 2).val • T u2 = 0
          simp
        map_add' := fun c d => by
          change (c 0 + d 0).val • u1 + (c 1 + d 1).val • T u1 + (c 2 + d 2).val • u2 + (c 3 + d 3).val • T u2 = _
          simp only [hadd_smul]; abel }
    have hinj : Function.Injective hom := by
      rw [injective_iff_map_eq_zero]; intro c hc
      change (c 0).val • u1 + (c 1).val • T u1 + (c 2).val • u2 + (c 3).val • T u2 = 0 at hc
      have heq : (c 2).val • u2 + (c 3).val • T u2 = (c 0).val • u1 + (c 1).val • T u1 := by
        have h1 : ((c 0).val • u1 + (c 1).val • T u1) + ((c 2).val • u2 + (c 3).val • T u2) = 0 := by
          simpa [add_assoc] using hc
        have := congrArg (· + ((c 2).val • u2 + (c 3).val • T u2)) h1
        simpa [add_assoc, hz2] using this.symm
      have hinW1 : (c 0).val • u1 + (c 1).val • T u1 ∈ W1 := by
        rcases zmod2_eq (c 0) with h0 | h0 <;> rcases zmod2_eq (c 1) with h1 | h1 <;> simp only [h0, h1, zmod2_val_zero, zmod2_val_one, zero_smul, one_smul, zero_add, add_zero, W1, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      have ⟨hc2, hc3⟩ := hW_disj (c 2) (c 3) (heq ▸ hinW1)
      have hK0 : (c 0).val • u1 + (c 1).val • T u1 = 0 := by
        rw [← heq, hc2, hc3]; simp
      have ⟨hc0, hc1⟩ := hplane_indep u1 hu1K hu1_ne (c 0) (c 1) hK0
      ext i; fin_cases i <;> assumption
    let σ := AddEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, rfl⟩)
    refine ⟨σ, fun c => ?_⟩
    change T ((c 0).val • u1 + (c 1).val • T u1 + (c 2).val • u2 + (c 3).val • T u2) =
      (c 1).val • u1 + (c 0 + c 1).val • T u1 + (c 3).val • u2 + (c 2 + c 3).val • T u2
    simp only [map_add, map_nsmul, hT2_in_K u1 hu1K, hT2_in_K u2 hu2K, hadd_smul, smul_add]
    abel

/-! ### Coxeter 20-relation normal form: at most 4 central `C_2`-extensions of `S_4` -/

private structure IsCoxeterS4Ext (G : Type*) [Group G] (a c : ZMod 2) where
  z : G
  t1 : G
  t2 : G
  t3 : G
  ψ : G →* Equiv.Perm (Fin 4)
  hz_ne : z ≠ 1
  hz_sq : z * z = 1
  hz_cent : ∀ g : G, z * g = g * z
  hψ_z : ψ z = 1
  hψ_1 : ψ t1 = Equiv.swap 0 1
  hψ_2 : ψ t2 = Equiv.swap 1 2
  hψ_3 : ψ t3 = Equiv.swap 2 3
  ht1_sq : t1 * t1 = z ^ a.val
  ht2_sq : t2 * t2 = z ^ a.val
  ht3_sq : t3 * t3 = z ^ a.val
  h12 : (t1 * t2) ^ 3 = 1
  h23 : (t2 * t3) ^ 3 = 1
  h13 : (t1 * t3) ^ 2 = z ^ c.val

private def wordA {G : Type*} [Group G] (t1 : G) : Fin 2 → G
  | 0 => 1
  | 1 => t1

private def wordB {G : Type*} [Group G] (t1 t2 : G) : Fin 3 → G
  | 0 => 1
  | 1 => t2
  | 2 => t2 * t1

private def wordC {G : Type*} [Group G] (t1 t2 t3 : G) : Fin 4 → G
  | 0 => 1
  | 1 => t3
  | 2 => t3 * t2
  | 3 => t3 * t2 * t1

private lemma s4_coxeter_word_inj :
    Function.Injective (fun p : Fin 2 × Fin 3 × Fin 4 =>
      wordA (Equiv.swap (0 : Fin 4) 1) p.1 *
      wordB (Equiv.swap 0 1) (Equiv.swap 1 2) p.2.1 *
      wordC (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 2 3) p.2.2) := by
  decide

private def coxPushA (a : ZMod 2) : Fin 2 → ZMod 2 × Fin 2
  | 0 => (0, 1)
  | 1 => (a, 0)

private def coxPushB (a : ZMod 2) : Fin 3 → Fin 2 → ZMod 2 × Option Unit × Fin 3
  | 0, 0 => (0, some (), 0)
  | 0, 1 => (0, none, 1)
  | 1, 0 => (0, none, 2)
  | 1, 1 => (a, none, 0)
  | 2, 0 => (a, none, 1)
  | 2, 1 => (a, some (), 2)

private def coxPushC (a c : ZMod 2) : Fin 4 → Fin 3 → ZMod 2 × Option (Fin 2) × Fin 4
  | 0, 0 => (0, some 0, 0)
  | 0, 1 => (0, some 1, 0)
  | 0, 2 => (0, none, 1)
  | 1, 0 => (c, some 0, 1)
  | 1, 1 => (0, none, 2)
  | 1, 2 => (a, none, 0)
  | 2, 0 => (0, none, 3)
  | 2, 1 => (a, none, 1)
  | 2, 2 => (a, some 1, 2)
  | 3, 0 => (a, none, 2)
  | 3, 1 => (a + c, some 0, 3)
  | 3, 2 => (a + c, some 1, 3)

private def coxRmul (a c : ZMod 2) (st : ZMod 2 × Fin 2 × Fin 3 × Fin 4) (i : Fin 3) :
    ZMod 2 × Fin 2 × Fin 3 × Fin 4 :=
  let (e, ia, ib, ic) := st
  let (e1, g1, ic') := coxPushC a c ic i
  match g1 with
  | none => (e + e1, ia, ib, ic')
  | some j =>
    let (e2, g2, ib') := coxPushB a ib j
    match g2 with
    | none => (e + e1 + e2, ia, ib', ic')
    | some () =>
      let (e3, ia') := coxPushA a ia
      (e + e1 + e2 + e3, ia', ib', ic')

private lemma zpow2_add {G : Type*} [Group G] {z : G} (hz : z * z = 1) (x y : ZMod 2) :
    z ^ x.val * z ^ y.val = z ^ (x + y).val := by
  rcases zmod2_eq x with rfl | rfl <;> rcases zmod2_eq y with rfl | rfl <;> simp [hz, zmod2_add_self]

private def coxeterEval {K : Type*} [Group K] {a c : ZMod 2} (E : IsCoxeterS4Ext K a c)
    (s : ZMod 2 × Fin 2 × Fin 3 × Fin 4) : K :=
  E.z ^ s.1.val * wordA E.t1 s.2.1 * wordB E.t1 E.t2 s.2.2.1 * wordC E.t1 E.t2 E.t3 s.2.2.2

private lemma coxeter_eval_rmul {G : Type*} [Group G] {a c : ZMod 2} (E : IsCoxeterS4Ext G a c)
    (st : ZMod 2 × Fin 2 × Fin 3 × Fin 4) (i : Fin 3) :
    coxeterEval E st * ![E.t1, E.t2, E.t3] i = coxeterEval E (coxRmul a c st i) := by
  have hzpow_comm : ∀ (u : ZMod 2) (g : G), E.z ^ u.val * g = g * E.z ^ u.val := fun u g => by
    rcases zmod2_eq u with rfl | rfl <;> simp [E.hz_cent]
  have ht1_z : ∀ u : ZMod 2, E.t1 * E.z ^ u.val = E.z ^ u.val * E.t1 := fun u => (hzpow_comm u E.t1).symm
  have ht2_z : ∀ u : ZMod 2, E.t2 * E.z ^ u.val = E.z ^ u.val * E.t2 := fun u => (hzpow_comm u E.t2).symm
  have ht3_z : ∀ u : ZMod 2, E.t3 * E.z ^ u.val = E.z ^ u.val * E.t3 := fun u => (hzpow_comm u E.t3).symm
  have hwA_z : ∀ ia (u : ZMod 2), wordA E.t1 ia * E.z ^ u.val = E.z ^ u.val * wordA E.t1 ia :=
    fun ia u => (hzpow_comm u _).symm
  have hwB_z : ∀ ib (u : ZMod 2), wordB E.t1 E.t2 ib * E.z ^ u.val = E.z ^ u.val * wordB E.t1 E.t2 ib :=
    fun ib u => (hzpow_comm u _).symm
  have ht1_inv : E.t1⁻¹ = E.t1 * E.z ^ a.val := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, E.ht1_sq, zpow2_add E.hz_sq, zmod2_add_self]; simp
  have ht2_inv : E.t2⁻¹ = E.t2 * E.z ^ a.val := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, E.ht2_sq, zpow2_add E.hz_sq, zmod2_add_self]; simp
  have ht3_inv : E.t3⁻¹ = E.t3 * E.z ^ a.val := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, E.ht3_sq, zpow2_add E.hz_sq, zmod2_add_self]; simp
  have hbraid12 : E.t2 * E.t1 * E.t2 = E.z ^ a.val * (E.t1 * E.t2 * E.t1) := by
    have h := E.h12
    have hpow : (E.t1 * E.t2) ^ 3 = (E.t1 * E.t2 * E.t1) * (E.t2 * E.t1 * E.t2) := by
      simp only [pow_succ, pow_zero, one_mul]; group
    rw [hpow] at h
    have hinv : E.t2 * E.t1 * E.t2 = (E.t1 * E.t2 * E.t1)⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [hinv, mul_inv_rev, mul_inv_rev, ht1_inv, ht2_inv]
    calc E.t1 * E.z ^ a.val * (E.t2 * E.z ^ a.val * (E.t1 * E.z ^ a.val))
        = E.z ^ a.val * E.t1 * (E.z ^ a.val * E.t2 * (E.z ^ a.val * E.t1)) := by
            rw [ht1_z, ht2_z]
      _ = E.z ^ a.val * (E.t1 * E.z ^ a.val) * (E.t2 * E.z ^ a.val) * E.t1 := by group
      _ = E.z ^ a.val * (E.z ^ a.val * E.t1) * (E.z ^ a.val * E.t2) * E.t1 := by rw [ht1_z, ht2_z]
      _ = E.z ^ a.val * E.z ^ a.val * (E.t1 * E.z ^ a.val) * E.t2 * E.t1 := by group
      _ = E.z ^ a.val * E.z ^ a.val * (E.z ^ a.val * E.t1) * E.t2 * E.t1 := by rw [ht1_z]
      _ = (E.z ^ a.val * E.z ^ a.val * E.z ^ a.val) * (E.t1 * E.t2 * E.t1) := by group
      _ = E.z ^ a.val * (E.t1 * E.t2 * E.t1) := by
            rw [zpow2_add E.hz_sq, zpow2_add E.hz_sq, zmod2_add_self, zero_add]
  have hbraid23 : E.t3 * E.t2 * E.t3 = E.z ^ a.val * (E.t2 * E.t3 * E.t2) := by
    have h := E.h23
    have hpow : (E.t2 * E.t3) ^ 3 = (E.t2 * E.t3 * E.t2) * (E.t3 * E.t2 * E.t3) := by
      simp only [pow_succ, pow_zero, one_mul]; group
    rw [hpow] at h
    have hinv : E.t3 * E.t2 * E.t3 = (E.t2 * E.t3 * E.t2)⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [hinv, mul_inv_rev, mul_inv_rev, ht2_inv, ht3_inv]
    calc E.t2 * E.z ^ a.val * (E.t3 * E.z ^ a.val * (E.t2 * E.z ^ a.val))
        = E.z ^ a.val * E.t2 * (E.z ^ a.val * E.t3 * (E.z ^ a.val * E.t2)) := by
            rw [ht2_z, ht3_z]
      _ = E.z ^ a.val * (E.t2 * E.z ^ a.val) * (E.t3 * E.z ^ a.val) * E.t2 := by group
      _ = E.z ^ a.val * (E.z ^ a.val * E.t2) * (E.z ^ a.val * E.t3) * E.t2 := by rw [ht2_z, ht3_z]
      _ = E.z ^ a.val * E.z ^ a.val * (E.t2 * E.z ^ a.val) * E.t3 * E.t2 := by group
      _ = E.z ^ a.val * E.z ^ a.val * (E.z ^ a.val * E.t2) * E.t3 * E.t2 := by rw [ht2_z]
      _ = (E.z ^ a.val * E.z ^ a.val * E.z ^ a.val) * (E.t2 * E.t3 * E.t2) := by group
      _ = E.z ^ a.val * (E.t2 * E.t3 * E.t2) := by
            rw [zpow2_add E.hz_sq, zpow2_add E.hz_sq, zmod2_add_self, zero_add]
  have hcomm13 : E.t3 * E.t1 = E.z ^ c.val * (E.t1 * E.t3) := by
    have h := E.h13
    rw [sq] at h
    have h2 : E.t3 * E.t1 = E.t1⁻¹ * E.z ^ c.val * E.t3⁻¹ := by
      calc E.t3 * E.t1 = E.t1⁻¹ * ((E.t1 * E.t3) * (E.t1 * E.t3)) * E.t3⁻¹ := by group
        _ = E.t1⁻¹ * E.z ^ c.val * E.t3⁻¹ := by rw [h]
    rw [h2, ht1_inv, ht3_inv]
    calc E.t1 * E.z ^ a.val * E.z ^ c.val * (E.t3 * E.z ^ a.val)
        = E.z ^ a.val * (E.t1 * E.z ^ c.val) * (E.z ^ a.val * E.t3) := by rw [ht1_z, ht3_z]; group
      _ = E.z ^ a.val * E.z ^ c.val * (E.t1 * E.z ^ a.val) * E.t3 := by rw [ht1_z]; group
      _ = (E.z ^ a.val * E.z ^ c.val * E.z ^ a.val) * (E.t1 * E.t3) := by rw [ht1_z]; group
      _ = E.z ^ c.val * (E.t1 * E.t3) := by
            rw [zpow2_add E.hz_sq, zpow2_add E.hz_sq, add_comm a c, add_assoc, zmod2_add_self, add_zero]
  have hpA : ∀ ia : Fin 2, wordA E.t1 ia * E.t1 = E.z ^ (coxPushA a ia).1.val * wordA E.t1 (coxPushA a ia).2 := by
    intro ia; fin_cases ia <;> simp [wordA, coxPushA, E.ht1_sq]
  have hpB : ∀ (ib : Fin 3) (j : Fin 2),
      wordB E.t1 E.t2 ib * (![E.t1, E.t2] j) =
      E.z ^ (coxPushB a ib j).1.val *
      (match (coxPushB a ib j).2.1 with | none => 1 | some () => E.t1) *
      wordB E.t1 E.t2 (coxPushB a ib j).2.2 := by
    intro ib j; fin_cases ib <;> fin_cases j
    · simp [wordB, coxPushB]
    · simp [wordB, coxPushB]
    · simp [wordB, coxPushB]
    · simp [wordB, coxPushB, E.ht2_sq]
    · simp [wordB, coxPushB, mul_assoc, E.ht1_sq, ht2_z]
    · simp [wordB, coxPushB, hbraid12, mul_assoc]
  have hpC : ∀ (ic : Fin 4) (k : Fin 3),
      wordC E.t1 E.t2 E.t3 ic * (![E.t1, E.t2, E.t3] k) =
      E.z ^ (coxPushC a c ic k).1.val *
      (match (coxPushC a c ic k).2.1 with | none => 1 | some j => ![E.t1, E.t2] j) *
      wordC E.t1 E.t2 E.t3 (coxPushC a c ic k).2.2 := by
    intro ic k; fin_cases ic <;> fin_cases k
    · simp [wordC, coxPushC]
    · simp [wordC, coxPushC]
    · simp [wordC, coxPushC]
    · simp [wordC, coxPushC, hcomm13, mul_assoc]
    · simp [wordC, coxPushC]
    · simp [wordC, coxPushC, E.ht3_sq]
    · simp [wordC, coxPushC, mul_assoc]
    · simp [wordC, coxPushC, mul_assoc, E.ht2_sq, ht3_z]
    · simp [wordC, coxPushC, hbraid23, mul_assoc]
    · change E.t3 * E.t2 * E.t1 * E.t1 = E.z ^ a.val * 1 * (E.t3 * E.t2)
      calc E.t3 * E.t2 * E.t1 * E.t1
          = E.t3 * E.t2 * (E.t1 * E.t1) := by group
        _ = E.t3 * (E.t2 * E.z ^ a.val) := by rw [E.ht1_sq, mul_assoc]
        _ = (E.t3 * E.z ^ a.val) * E.t2 := by rw [ht2_z, mul_assoc]
        _ = E.z ^ a.val * 1 * (E.t3 * E.t2) := by rw [ht3_z]; group
    · change E.t3 * E.t2 * E.t1 * E.t2 = E.z ^ (a + c).val * E.t1 * (E.t3 * E.t2 * E.t1)
      calc E.t3 * E.t2 * E.t1 * E.t2
          = E.t3 * (E.t2 * E.t1 * E.t2) := by group
        _ = (E.t3 * E.z ^ a.val) * (E.t1 * E.t2 * E.t1) := by rw [hbraid12, ← mul_assoc]
        _ = E.z ^ a.val * ((E.t3 * E.t1) * E.t2 * E.t1) := by rw [ht3_z]; group
        _ = (E.z ^ a.val * E.z ^ c.val) * E.t1 * (E.t3 * E.t2 * E.t1) := by rw [hcomm13]; group
        _ = E.z ^ (a + c).val * E.t1 * (E.t3 * E.t2 * E.t1) := by rw [zpow2_add E.hz_sq]
    · change E.t3 * E.t2 * E.t1 * E.t3 = E.z ^ (a + c).val * E.t2 * (E.t3 * E.t2 * E.t1)
      have ht13 : E.t1 * E.t3 = E.z ^ c.val * (E.t3 * E.t1) := by
        rw [hcomm13, ← mul_assoc, zpow2_add E.hz_sq, zmod2_add_self]; simp
      calc E.t3 * E.t2 * E.t1 * E.t3
          = E.t3 * E.t2 * (E.t1 * E.t3) := by group
        _ = E.t3 * (E.t2 * E.z ^ c.val) * (E.t3 * E.t1) := by rw [ht13]; group
        _ = (E.t3 * E.z ^ c.val) * (E.t2 * E.t3 * E.t1) := by rw [ht2_z]; group
        _ = E.z ^ c.val * ((E.t3 * E.t2 * E.t3) * E.t1) := by rw [ht3_z]; group
        _ = (E.z ^ c.val * E.z ^ a.val) * E.t2 * (E.t3 * E.t2 * E.t1) := by rw [hbraid23]; group
        _ = E.z ^ (a + c).val * E.t2 * (E.t3 * E.t2 * E.t1) := by rw [zpow2_add E.hz_sq, add_comm c a]
  rcases st with ⟨e, ia, ib, ic⟩
  dsimp only [coxeterEval, coxRmul]
  rw [mul_assoc (E.z ^ e.val * wordA E.t1 ia * wordB E.t1 E.t2 ib), hpC ic i]
  have hpullAB : ∀ (u v : ZMod 2) (m : G),
      E.z ^ u.val * wordA E.t1 ia * wordB E.t1 E.t2 ib * (E.z ^ v.val * m) =
      E.z ^ (u + v).val * wordA E.t1 ia * wordB E.t1 E.t2 ib * m := fun u v m => by
    calc E.z ^ u.val * wordA E.t1 ia * wordB E.t1 E.t2 ib * (E.z ^ v.val * m)
        = E.z ^ u.val * wordA E.t1 ia * (wordB E.t1 E.t2 ib * E.z ^ v.val) * m := by group
      _ = E.z ^ u.val * (wordA E.t1 ia * E.z ^ v.val) * wordB E.t1 E.t2 ib * m := by rw [hwB_z]; group
      _ = (E.z ^ u.val * E.z ^ v.val) * wordA E.t1 ia * wordB E.t1 E.t2 ib * m := by rw [hwA_z]; group
      _ = E.z ^ (u + v).val * wordA E.t1 ia * wordB E.t1 E.t2 ib * m := by rw [zpow2_add E.hz_sq]
  have hpullA : ∀ (u v : ZMod 2) (m : G),
      E.z ^ u.val * wordA E.t1 ia * (E.z ^ v.val * m) =
      E.z ^ (u + v).val * wordA E.t1 ia * m := fun u v m => by
    calc E.z ^ u.val * wordA E.t1 ia * (E.z ^ v.val * m)
        = E.z ^ u.val * (wordA E.t1 ia * E.z ^ v.val) * m := by group
      _ = (E.z ^ u.val * E.z ^ v.val) * wordA E.t1 ia * m := by rw [hwA_z]; group
      _ = E.z ^ (u + v).val * wordA E.t1 ia * m := by rw [zpow2_add E.hz_sq]
  cases hg1 : (coxPushC a c ic i).2.1 with
  | none =>
    simp only [mul_one, mul_assoc]
    simpa [mul_assoc] using hpullAB e (coxPushC a c ic i).1 (wordC E.t1 E.t2 E.t3 (coxPushC a c ic i).2.2)
  | some j =>
    rw [mul_assoc (E.z ^ (coxPushC a c ic i).1.val), hpullAB]
    rw [← mul_assoc (E.z ^ (e + (coxPushC a c ic i).1).val * wordA E.t1 ia * wordB E.t1 E.t2 ib),
        mul_assoc (E.z ^ (e + (coxPushC a c ic i).1).val * wordA E.t1 ia), hpB ib j]
    cases hg2 : (coxPushB a ib j).2.1 with
    | none =>
      simp only [mul_one, hg2]
      rw [hpullA]
    | some u =>
      cases u
      simp only [hg2]
      rw [mul_assoc (E.z ^ (coxPushB a ib j).1.val), hpullA]
      rw [← mul_assoc (E.z ^ (e + (coxPushC a c ic i).1 + (coxPushB a ib j).1).val * wordA E.t1 ia),
          mul_assoc (E.z ^ (e + (coxPushC a c ic i).1 + (coxPushB a ib j).1).val), hpA ia]
      rw [← mul_assoc (E.z ^ (e + (coxPushC a c ic i).1 + (coxPushB a ib j).1).val),
          zpow2_add E.hz_sq]

private lemma coxeter_eval_bij {K : Type*} [Group K] [Finite K] {a c : ZMod 2}
    (hK : Nat.card K = 48) (E : IsCoxeterS4Ext K a c) :
    Function.Bijective (coxeterEval E) := by
  haveI : Fintype K := Fintype.ofFinite K
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [← Nat.card_eq_fintype_card (α := K), hK]; decide⟩
  intro s₁ s₂ heq
  have hψ := congrArg E.ψ heq
  have hmap : ∀ s, E.ψ (coxeterEval E s) =
      wordA (Equiv.swap 0 1) s.2.1 *
      wordB (Equiv.swap 0 1) (Equiv.swap 1 2) s.2.2.1 *
      wordC (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 2 3) s.2.2.2 := by
    intro ⟨e, ia, ib, ic⟩
    dsimp only [coxeterEval]
    have hze : E.ψ (E.z ^ e.val) = 1 := by rw [map_pow, E.hψ_z, one_pow]
    have hA : E.ψ (wordA E.t1 ia) = wordA (Equiv.swap 0 1) ia := by
      fin_cases ia <;> simp [wordA, E.hψ_1]
    have hB : E.ψ (wordB E.t1 E.t2 ib) = wordB (Equiv.swap 0 1) (Equiv.swap 1 2) ib := by
      fin_cases ib <;> simp [wordB, E.hψ_1, E.hψ_2]
    have hC : E.ψ (wordC E.t1 E.t2 E.t3 ic) =
        wordC (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 2 3) ic := by
      fin_cases ic <;> simp [wordC, E.hψ_1, E.hψ_2, E.hψ_3]
    rw [map_mul, map_mul, map_mul, hze, one_mul, hA, hB, hC]
  rw [hmap s₁, hmap s₂] at hψ
  have hp := s4_coxeter_word_inj hψ
  have hia : s₁.2.1 = s₂.2.1 := congrArg Prod.fst hp
  have hib : s₁.2.2.1 = s₂.2.2.1 := congrArg (fun p => p.2.1) hp
  have hic : s₁.2.2.2 = s₂.2.2.2 := congrArg (fun p => p.2.2) hp
  dsimp only [coxeterEval] at heq
  rw [hia, hib, hic] at heq
  have hz : E.z ^ s₁.1.val = E.z ^ s₂.1.val :=
    mul_right_cancel (mul_right_cancel (mul_right_cancel heq))
  have he : s₁.1 = s₂.1 := by
    rcases zmod2_eq s₁.1 with h1 | h1 <;> rcases zmod2_eq s₂.1 with h2 | h2 <;> simp_all [E.hz_ne, E.hz_ne.symm]
  exact Prod.ext he (Prod.ext hia (Prod.ext hib hic))

private lemma coxeter_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : Nat.card G = 48) (hH : Nat.card H = 48) {a c : ZMod 2}
    (EG : IsCoxeterS4Ext G a c) (EH : IsCoxeterS4Ext H a c) : Nonempty (G ≃* H) := by
  let eG := Equiv.ofBijective (coxeterEval EG) (coxeter_eval_bij hG EG)
  let eH := Equiv.ofBijective (coxeterEval EH) (coxeter_eval_bij hH EH)
  let φ : G ≃ H := eG.symm.trans eH
  have hφ_eval : ∀ s, φ (coxeterEval EG s) = coxeterEval EH s := fun s => by
    change eH (eG.symm (eG s)) = eH s; rw [eG.symm_apply_apply]
  have hφ_one : φ 1 = 1 := by
    have h1G : (1 : G) = coxeterEval EG (0, 0, 0, 0) := by simp [coxeterEval, wordA, wordB, wordC]
    have h1H : (1 : H) = coxeterEval EH (0, 0, 0, 0) := by simp [coxeterEval, wordA, wordB, wordC]
    rw [h1G, hφ_eval, ← h1H]
  have hrmul_z : ∀ s, φ (coxeterEval EG s * EG.z) = φ (coxeterEval EG s) * EH.z := fun ⟨e, ia, ib, ic⟩ => by
    have hstepG : coxeterEval EG (e, ia, ib, ic) * EG.z = coxeterEval EG (e + 1, ia, ib, ic) := by
      dsimp only [coxeterEval]
      rw [← EG.hz_cent (EG.z ^ e.val * wordA EG.t1 ia * wordB EG.t1 EG.t2 ib * wordC EG.t1 EG.t2 EG.t3 ic)]
      have hz1 : EG.z = EG.z ^ (1 : ZMod 2).val := by simp
      calc EG.z * (EG.z ^ e.val * wordA EG.t1 ia * wordB EG.t1 EG.t2 ib * wordC EG.t1 EG.t2 EG.t3 ic)
          = (EG.z ^ (1 : ZMod 2).val * EG.z ^ e.val) * wordA EG.t1 ia * wordB EG.t1 EG.t2 ib *
              wordC EG.t1 EG.t2 EG.t3 ic := by nth_rw 1 [hz1]; group
        _ = EG.z ^ (e + 1).val * wordA EG.t1 ia * wordB EG.t1 EG.t2 ib *
              wordC EG.t1 EG.t2 EG.t3 ic := by rw [zpow2_add EG.hz_sq, add_comm]
    have hstepH : coxeterEval EH (e, ia, ib, ic) * EH.z = coxeterEval EH (e + 1, ia, ib, ic) := by
      dsimp only [coxeterEval]
      rw [← EH.hz_cent (EH.z ^ e.val * wordA EH.t1 ia * wordB EH.t1 EH.t2 ib * wordC EH.t1 EH.t2 EH.t3 ic)]
      have hz1 : EH.z = EH.z ^ (1 : ZMod 2).val := by simp
      calc EH.z * (EH.z ^ e.val * wordA EH.t1 ia * wordB EH.t1 EH.t2 ib * wordC EH.t1 EH.t2 EH.t3 ic)
          = (EH.z ^ (1 : ZMod 2).val * EH.z ^ e.val) * wordA EH.t1 ia * wordB EH.t1 EH.t2 ib *
              wordC EH.t1 EH.t2 EH.t3 ic := by nth_rw 1 [hz1]; group
        _ = EH.z ^ (e + 1).val * wordA EH.t1 ia * wordB EH.t1 EH.t2 ib *
              wordC EH.t1 EH.t2 EH.t3 ic := by rw [zpow2_add EH.hz_sq, add_comm]
    rw [hstepG, hφ_eval, hφ_eval, hstepH]
  have hrmul_gen : ∀ (s : ZMod 2 × Fin 2 × Fin 3 × Fin 4) (i : Fin 3),
      φ (coxeterEval EG s * ![EG.t1, EG.t2, EG.t3] i) = φ (coxeterEval EG s) * ![EH.t1, EH.t2, EH.t3] i := fun s i => by
    rw [coxeter_eval_rmul EG s i, hφ_eval, hφ_eval, coxeter_eval_rmul EH s i]
  have hmul_of_right : ∀ x y : G,
      (∀ g : G, φ (g * x) = φ g * φ x) → (∀ g : G, φ (g * y) = φ g * φ y) →
      ∀ g : G, φ (g * (x * y)) = φ g * φ (x * y) := fun x y hx hy g => by
    have hxy : φ (x * y) = φ x * φ y := by simpa [hφ_one] using hy x
    rw [← mul_assoc, hy (g * x), hx g, mul_assoc, hxy]
  have hz_ok : ∀ g : G, φ (g * EG.z) = φ g * φ EG.z := fun g => by
    have hφz : φ EG.z = EH.z := by
      have : EG.z = coxeterEval EG (1, 0, 0, 0) := by simp [coxeterEval, wordA, wordB, wordC]
      rw [this, hφ_eval]; simp [coxeterEval, wordA, wordB, wordC]
    obtain ⟨s, rfl⟩ := eG.surjective g
    rw [hφz]; exact hrmul_z s
  have ht_ok : ∀ (i : Fin 3) (g : G), φ (g * ![EG.t1, EG.t2, EG.t3] i) =
      φ g * φ (![EG.t1, EG.t2, EG.t3] i) := fun i g => by
    have hφt : φ (![EG.t1, EG.t2, EG.t3] i) = ![EH.t1, EH.t2, EH.t3] i := by
      fin_cases i
      · change φ EG.t1 = EH.t1
        have h1 : EG.t1 = coxeterEval EG (0, 1, 0, 0) := by simp [coxeterEval, wordA, wordB, wordC]
        rw [h1, hφ_eval]; simp [coxeterEval, wordA, wordB, wordC]
      · change φ EG.t2 = EH.t2
        have h2 : EG.t2 = coxeterEval EG (0, 0, 1, 0) := by simp [coxeterEval, wordA, wordB, wordC]
        rw [h2, hφ_eval]; simp [coxeterEval, wordA, wordB, wordC]
      · change φ EG.t3 = EH.t3
        have h3 : EG.t3 = coxeterEval EG (0, 0, 0, 1) := by simp [coxeterEval, wordA, wordB, wordC]
        rw [h3, hφ_eval]; simp [coxeterEval, wordA, wordB, wordC]
    obtain ⟨s, rfl⟩ := eG.surjective g
    rw [hφt]; exact hrmul_gen s i
  have ht1_ok : ∀ g : G, φ (g * EG.t1) = φ g * φ EG.t1 := ht_ok 0
  have ht2_ok : ∀ g : G, φ (g * EG.t2) = φ g * φ EG.t2 := ht_ok 1
  have ht3_ok : ∀ g : G, φ (g * EG.t3) = φ g * φ EG.t3 := ht_ok 2
  have hone_ok : ∀ g : G, φ (g * 1) = φ g * φ 1 := fun g => by simp [hφ_one]
  have hall : ∀ h g : G, φ (g * h) = φ g * φ h := fun h => by
    obtain ⟨⟨e, ia, ib, ic⟩, rfl⟩ := eG.surjective h
    change ∀ g, φ (g * (EG.z ^ e.val * wordA EG.t1 ia * wordB EG.t1 EG.t2 ib * wordC EG.t1 EG.t2 EG.t3 ic)) = _
    have he_ok : ∀ g, φ (g * EG.z ^ e.val) = φ g * φ (EG.z ^ e.val) := by
      rcases zmod2_eq e with rfl | rfl
      · simpa using hone_ok
      · simpa using hz_ok
    have ha_ok : ∀ g, φ (g * wordA EG.t1 ia) = φ g * φ (wordA EG.t1 ia) := by
      fin_cases ia
      · exact hone_ok
      · exact ht1_ok
    have hb_ok : ∀ g, φ (g * wordB EG.t1 EG.t2 ib) = φ g * φ (wordB EG.t1 EG.t2 ib) := by
      fin_cases ib
      · exact hone_ok
      · exact ht2_ok
      · exact hmul_of_right _ _ ht2_ok ht1_ok
    have hc_ok : ∀ g, φ (g * wordC EG.t1 EG.t2 EG.t3 ic) = φ g * φ (wordC EG.t1 EG.t2 EG.t3 ic) := by
      fin_cases ic
      · exact hone_ok
      · exact ht3_ok
      · exact hmul_of_right _ _ ht3_ok ht2_ok
      · exact hmul_of_right _ _ (hmul_of_right _ _ ht3_ok ht2_ok) ht1_ok
    exact hmul_of_right _ _ (hmul_of_right _ _ (hmul_of_right _ _ he_ok ha_ok) hb_ok) hc_ok
  exact ⟨{ φ with map_mul' := fun g h => hall h g }⟩

private lemma exists_coxeter_of_central_s4 {G : Type*} [Group G] [Finite G]
    (ψ : G →* Equiv.Perm (Fin 4)) (hsurj : Function.Surjective ψ)
    (hker : Nat.card ψ.ker = 2) :
    ∃ a c : ZMod 2, Nonempty (IsCoxeterS4Ext G a c) := by
  classical
  haveI : Fintype ψ.ker := Fintype.ofFinite _
  obtain ⟨⟨z, hzK⟩, hz1⟩ : ∃ x : ψ.ker, x ≠ 1 := by
    haveI : Nontrivial ψ.ker := nontrivial_of_one_lt_natCard (by omega)
    exact exists_ne 1
  have hz_ne : z ≠ 1 := fun h => hz1 (Subtype.ext h)
  have hker_mem : ∀ g ∈ ψ.ker, g = 1 ∨ g = z := fun g hg => by
    by_contra h; push Not at h
    have hsub : ({1, ⟨z, hzK⟩, ⟨g, hg⟩} : Finset ψ.ker).card ≤ Fintype.card ψ.ker := Finset.card_le_univ _
    have hc3 : ({1, ⟨z, hzK⟩, ⟨g, hg⟩} : Finset ψ.ker).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hz_ne.symm, h.1.symm]),
          Finset.card_pair (by simp [Subtype.ext_iff, h.2.symm])]
    rw [← Nat.card_eq_fintype_card, hker] at hsub; omega
  have hker_pow : ∀ g ∈ ψ.ker, ∃ e : ZMod 2, g = z ^ e.val := fun g hg => by
    rcases hker_mem g hg with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hz_sq : z * z = 1 := by
    have h := pow_card_eq_one' (x := (⟨z, hzK⟩ : ψ.ker))
    rw [hker, sq] at h; exact congrArg Subtype.val h
  have hz_cent : ∀ g : G, z * g = g * z := fun g => by
    have hconj : g * z * g⁻¹ ∈ ψ.ker := (MonoidHom.normal_ker ψ).conj_mem z hzK g
    rcases hker_mem _ hconj with h1 | h2
    · exfalso; apply hz_ne; calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
        _ = 1 := by rw [h1]; group
    · calc z * g = (g * z * g⁻¹) * g := by rw [h2]
        _ = g * z := by group
  have hzpow_comm : ∀ (e : ZMod 2) (g : G), z ^ e.val * g = g * z ^ e.val := fun e g => by
    rcases zmod2_eq e with rfl | rfl <;> simp [hz_cent]
  obtain ⟨u1, hu1⟩ := hsurj (Equiv.swap 0 1)
  obtain ⟨u2, hu2⟩ := hsurj (Equiv.swap 1 2)
  obtain ⟨u3, hu3⟩ := hsurj (Equiv.swap 2 3)
  have hu1_sq_k : u1 * u1 ∈ ψ.ker := by
    change ψ (u1 * u1) = 1; rw [map_mul, hu1]; decide
  obtain ⟨a, ha⟩ := hker_pow _ hu1_sq_k
  have hconj_sq : ∀ x y w : G, ψ (w * x * w⁻¹) = ψ y → x * x = z ^ a.val → y * y = z ^ a.val := by
    intro x y w hψw hx2
    have hdiff : (w * x * w⁻¹)⁻¹ * y ∈ ψ.ker := by
      change ψ ((w * x * w⁻¹)⁻¹ * y) = 1; rw [map_mul, map_inv, hψw, inv_mul_cancel]
    obtain ⟨d, hd⟩ := hker_pow _ hdiff
    have hy : y = w * x * w⁻¹ * z ^ d.val := by rw [← hd]; group
    rw [hy]
    calc w * x * w⁻¹ * z ^ d.val * (w * x * w⁻¹ * z ^ d.val)
        = (w * x * w⁻¹) * (z ^ d.val * (w * x * w⁻¹)) * z ^ d.val := by group
      _ = (w * x * w⁻¹) * ((w * x * w⁻¹) * z ^ d.val) * z ^ d.val := by rw [hzpow_comm d (w * x * w⁻¹)]
      _ = w * (x * x) * w⁻¹ * (z ^ d.val * z ^ d.val) := by group
      _ = w * z ^ a.val * w⁻¹ * z ^ (d + d).val := by rw [hx2, zpow2_add hz_sq]
      _ = z ^ a.val := by
          rw [zmod2_add_self, zmod2_val_zero, pow_zero, mul_one,
            ← hzpow_comm a w, mul_assoc, mul_inv_cancel, mul_one]
  have hu2_sq : u2 * u2 = z ^ a.val :=
    hconj_sq u1 u2 (u1 * u2) (by simp only [map_mul, map_inv, hu1, hu2]; decide) ha
  have hu3_sq : u3 * u3 = z ^ a.val :=
    hconj_sq u2 u3 (u2 * u3) (by simp only [map_mul, map_inv, hu2, hu3]; decide) hu2_sq
  have h12k : (u1 * u2) ^ 3 ∈ ψ.ker := by
    change ψ _ = 1; rw [map_pow, map_mul, hu1, hu2]; decide
  obtain ⟨b1, hb1⟩ := hker_pow _ h12k
  let t1 := u1 * z ^ b1.val
  let t2 := u2
  have h23k : (t2 * u3) ^ 3 ∈ ψ.ker := by
    change ψ _ = 1; rw [map_pow, map_mul, hu2, hu3]; decide
  obtain ⟨b2, hb2⟩ := hker_pow _ h23k
  let t3 := u3 * z ^ b2.val
  have ht1_ψ : ψ t1 = Equiv.swap 0 1 := by
    simp only [t1, map_mul, map_pow, hu1, show ψ z = 1 from hzK, one_pow, mul_one]
  have ht3_ψ : ψ t3 = Equiv.swap 2 3 := by
    simp only [t3, map_mul, map_pow, hu3, show ψ z = 1 from hzK, one_pow, mul_one]
  have h13k : (t1 * t3) ^ 2 ∈ ψ.ker := by
    change ψ _ = 1; rw [map_pow, map_mul, ht1_ψ, ht3_ψ]; decide
  obtain ⟨c, hc⟩ := hker_pow _ h13k
  refine ⟨a, c, ⟨{
    z := z, t1 := t1, t2 := t2, t3 := t3, ψ := ψ
    hz_ne := hz_ne, hz_sq := hz_sq, hz_cent := hz_cent
    hψ_z := hzK, hψ_1 := ht1_ψ, hψ_2 := hu2, hψ_3 := ht3_ψ
    ht1_sq := by
      dsimp only [t1]
      calc u1 * z ^ b1.val * (u1 * z ^ b1.val)
          = u1 * (z ^ b1.val * u1) * z ^ b1.val := by group
        _ = u1 * (u1 * z ^ b1.val) * z ^ b1.val := by rw [hzpow_comm b1 u1]
        _ = (u1 * u1) * (z ^ b1.val * z ^ b1.val) := by group
        _ = z ^ a.val := by rw [ha, zpow2_add hz_sq, zmod2_add_self]; simp
    ht2_sq := hu2_sq
    ht3_sq := by
      dsimp only [t3]
      calc u3 * z ^ b2.val * (u3 * z ^ b2.val)
          = u3 * (z ^ b2.val * u3) * z ^ b2.val := by group
        _ = u3 * (u3 * z ^ b2.val) * z ^ b2.val := by rw [hzpow_comm b2 u3]
        _ = (u3 * u3) * (z ^ b2.val * z ^ b2.val) := by group
        _ = z ^ a.val := by rw [hu3_sq, zpow2_add hz_sq, zmod2_add_self]; simp
    h12 := by
      dsimp only [t1, t2]
      calc (u1 * z ^ b1.val * u2) ^ 3
          = (z ^ b1.val * (u1 * u2)) ^ 3 := by congr 1; rw [← hzpow_comm b1 u1, mul_assoc]
        _ = (z ^ b1.val) ^ 3 * (u1 * u2) ^ 3 := by
            rw [show ∀ p q : G, p * q = q * p → (p * q) ^ 3 = p ^ 3 * q ^ 3 from fun p q hpq => by
              simp only [pow_succ, pow_zero, one_mul]
              calc p * q * (p * q) * (p * q) = p * (q * p) * (q * p) * q := by group
                _ = p * (p * q) * (p * q) * q := by rw [← hpq]
                _ = p * p * (q * p) * q * q := by group
                _ = p * p * (p * q) * q * q := by rw [← hpq]
                _ = p * p * p * (q * q * q) := by group]
            exact hzpow_comm b1 (u1 * u2)
        _ = 1 := by
            rw [hb1]; rcases zmod2_eq b1 with rfl | rfl <;> simp [pow_succ, hz_sq, ← mul_assoc]
    h23 := by
      dsimp only [t2, t3]
      calc (u2 * (u3 * z ^ b2.val)) ^ 3
          = (z ^ b2.val * (u2 * u3)) ^ 3 := by congr 1; rw [← mul_assoc, ← hzpow_comm b2 (u2 * u3)]
        _ = (z ^ b2.val) ^ 3 * (u2 * u3) ^ 3 := by
            rw [show ∀ p q : G, p * q = q * p → (p * q) ^ 3 = p ^ 3 * q ^ 3 from fun p q hpq => by
              simp only [pow_succ, pow_zero, one_mul]
              calc p * q * (p * q) * (p * q) = p * (q * p) * (q * p) * q := by group
                _ = p * (p * q) * (p * q) * q := by rw [← hpq]
                _ = p * p * (q * p) * q * q := by group
                _ = p * p * (p * q) * q * q := by rw [← hpq]
                _ = p * p * p * (q * q * q) := by group]
            exact hzpow_comm b2 (u2 * u3)
        _ = 1 := by
            rw [hb2]; rcases zmod2_eq b2 with rfl | rfl <;> simp [pow_succ, hz_sq, ← mul_assoc]
    h13 := hc
  }⟩⟩

/-! ### Unified Sylow-3 trichotomy for `|G| = 3 * 2^a` (`a ∈ {2, 3, 4}`) -/

private lemma s4_index_two_eq_alt (H : Subgroup (Equiv.Perm (Fin 4))) (hH : Nat.card H = 12) :
    H = alternatingGroup (Fin 4) := by
  classical
  have hidx : H.index = 2 := by
    have hm := Subgroup.card_mul_index H
    rw [hH, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hm
    norm_num [Nat.factorial] at hm; omega
  haveI : H.Normal := sg_normal_of_index_two hidx
  have hsq : ∀ σ : Equiv.Perm (Fin 4), σ * σ ∈ H := fun σ => by
    have hq : (QuotientGroup.mk σ : Equiv.Perm (Fin 4) ⧸ H) ^ 2 = 1 := by
      have hc : Nat.card (Equiv.Perm (Fin 4) ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hidx]
      exact hc ▸ pow_card_eq_one'
    rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hq
    exact hq
  have h3cyc : ∀ σ : Equiv.Perm (Fin 4), σ ∈ alternatingGroup (Fin 4) → σ ^ 3 = 1 → σ ∈ H := by
    intro σ _ hσ3
    have : σ = (σ * σ) * (σ * σ) := by
      calc σ = 1 * σ := (one_mul σ).symm
        _ = σ ^ 3 * σ := by rw [hσ3]
        _ = (σ * σ) * (σ * σ) := by simp only [pow_succ, pow_zero, one_mul]; group
    rw [this]; exact hsq (σ * σ)
  have hcnt : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
      Equiv.Perm.sign σ = 1 ∧ σ ^ 3 = 1).card = 9 := by decide
  have hcard_inf_ge : 9 ≤ Nat.card (H ⊓ alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) := by
    rw [← hcnt]
    haveI : Fintype (H ⊓ alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective
      (fun x : {σ : Equiv.Perm (Fin 4) // Equiv.Perm.sign σ = 1 ∧ σ ^ 3 = 1} =>
        (⟨x.1, h3cyc x.1 (Equiv.Perm.mem_alternatingGroup.mpr x.2.1) x.2.2, Equiv.Perm.mem_alternatingGroup.mpr x.2.1⟩ : (H ⊓ alternatingGroup (Fin 4) : Subgroup _)))
      (fun a b h => Subtype.ext (congrArg (fun y : (H ⊓ alternatingGroup (Fin 4) : Subgroup _) => y.1) h)) |>.trans' (by rw [Fintype.card_subtype])
  have hdvd : Nat.card (H ⊓ alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) ∣ 12 := by
    have := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ alternatingGroup (Fin 4) ≤ H)
    rwa [hH] at this
  have heq12 : Nat.card (H ⊓ alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = 12 := by
    have hle12 : Nat.card (H ⊓ alternatingGroup (Fin 4) : Subgroup _) ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    rcases hdvd with ⟨k, hk⟩
    have : k = 1 := by nlinarith
    nlinarith
  have hAlt12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have he : Nat.card (alternatingGroup (Fin 4)) = (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.Perm.mem_alternatingGroup
    rw [he]; decide
  have hH_eq : H ⊓ alternatingGroup (Fin 4) = H :=
    sg_eq_of_le_card inf_le_left (by omega)
  have hA_eq : H ⊓ alternatingGroup (Fin 4) = alternatingGroup (Fin 4) :=
    sg_eq_of_le_card inf_le_right (by omega)
  exact hH_eq.symm.trans hA_eq

private def v4Set : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}

private lemma v4Set_mul : ∀ a ∈ v4Set, ∀ b ∈ v4Set, a * b ∈ v4Set := by decide
private lemma v4Set_inv : ∀ a ∈ v4Set, a⁻¹ ∈ v4Set := by decide
private lemma v4Set_conj_s1 : ∀ a ∈ v4Set, Equiv.swap 0 1 * a * (Equiv.swap 0 1)⁻¹ ∈ v4Set := by decide
private lemma v4Set_conj_s2 : ∀ a ∈ v4Set, Equiv.swap 1 2 * a * (Equiv.swap 1 2)⁻¹ ∈ v4Set := by decide
private lemma v4Set_conj_s3 : ∀ a ∈ v4Set, Equiv.swap 2 3 * a * (Equiv.swap 2 3)⁻¹ ∈ v4Set := by decide

private lemma v4Set_conj : ∀ a ∈ v4Set, ∀ g : Equiv.Perm (Fin 4), g * a * g⁻¹ ∈ v4Set := by
  let wEval : Fin 2 × Fin 3 × Fin 4 → Equiv.Perm (Fin 4) := fun t =>
    wordA (Equiv.swap 0 1) t.1 *
    wordB (Equiv.swap 0 1) (Equiv.swap 1 2) t.2.1 *
    wordC (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 2 3) t.2.2
  have hsurj : Function.Surjective wEval :=
    ((Fintype.bijective_iff_injective_and_card wEval).mpr
      ⟨fun _ _ h => s4_coxeter_word_inj h, by
        rw [Fintype.card_perm, Fintype.card_fin]; decide⟩).2
  have hmul : ∀ u v : Equiv.Perm (Fin 4),
      (∀ a ∈ v4Set, u * a * u⁻¹ ∈ v4Set) → (∀ a ∈ v4Set, v * a * v⁻¹ ∈ v4Set) →
      ∀ a ∈ v4Set, (u * v) * a * (u * v)⁻¹ ∈ v4Set := fun u v hu hv a ha => by
    have : (u * v) * a * (u * v)⁻¹ = u * (v * a * v⁻¹) * u⁻¹ := by group
    rw [this]; exact hu _ (hv a ha)
  have h1 : ∀ a ∈ v4Set, (1 : Equiv.Perm (Fin 4)) * a * 1⁻¹ ∈ v4Set := fun a ha => by simpa using ha
  intro a ha g
  obtain ⟨⟨ia, ib, ic⟩, rfl⟩ := hsurj g
  have hA : ∀ x ∈ v4Set, wordA (Equiv.swap 0 1) ia * x * (wordA (Equiv.swap 0 1) ia)⁻¹ ∈ v4Set := by
    fin_cases ia
    · exact h1
    · exact v4Set_conj_s1
  have hB : ∀ x ∈ v4Set, wordB (Equiv.swap 0 1) (Equiv.swap 1 2) ib * x *
      (wordB (Equiv.swap 0 1) (Equiv.swap 1 2) ib)⁻¹ ∈ v4Set := by
    fin_cases ib
    · exact h1
    · exact v4Set_conj_s2
    · exact hmul _ _ v4Set_conj_s2 v4Set_conj_s1
  have hC : ∀ x ∈ v4Set, wordC (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 2 3) ic * x *
      (wordC (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 2 3) ic)⁻¹ ∈ v4Set := by
    fin_cases ic
    · exact h1
    · exact v4Set_conj_s3
    · exact hmul _ _ v4Set_conj_s3 v4Set_conj_s2
    · exact hmul _ _ (hmul _ _ v4Set_conj_s3 v4Set_conj_s2) v4Set_conj_s1
  exact hmul _ _ (hmul _ _ hA hB) hC a ha
private lemma v4Set_sign : ∀ a ∈ v4Set, Equiv.Perm.sign a = 1 := by decide
private lemma v4Set_card : v4Set.card = 4 := by decide

private def v4Subgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := (v4Set : Set (Equiv.Perm (Fin 4)))
  one_mem' := by decide
  mul_mem' := fun ha hb => v4Set_mul _ ha _ hb
  inv_mem' := fun ha => v4Set_inv _ ha

private lemma v4_normal : v4Subgroup.Normal :=
  ⟨fun σ hσ g => v4Set_conj σ hσ g⟩

private lemma v4_card : Nat.card v4Subgroup = 4 := by
  have he : v4Subgroup ≃ {x : Equiv.Perm (Fin 4) // x ∈ v4Set} := Equiv.refl _
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact v4Set_card

private lemma v4_le_alt : v4Subgroup ≤ alternatingGroup (Fin 4) :=
  fun σ h => Equiv.Perm.mem_alternatingGroup.mpr (v4Set_sign σ h)

private lemma card_sylow3_of_3_mul_pow2 {G : Type*} [Group G] [Finite G] {a : ℕ}
    (hG : Nat.card G = 3 * 2 ^ a) (R : Sylow 3 G) : Nat.card R = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [R.card_eq_multiplicity, hG]
  have hf : (3 * 2 ^ a).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0)),
        Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_eq_same,
        Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), smul_zero, add_zero]
  rw [hf, pow_one]

private lemma card_sylow2_of_3_mul_pow2 {G : Type*} [Group G] [Finite G] {a : ℕ}
    (hG : Nat.card G = 3 * 2 ^ a) (P : Sylow 2 G) : Nat.card P = 2 ^ a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [P.card_eq_multiplicity, hG]
  have hf : (3 * 2 ^ a).factorization 2 = a := by
    rw [Nat.factorization_mul (by norm_num) (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0)),
        Finsupp.add_apply, Nat.prime_three.factorization,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
        Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add]
  rw [hf]

set_option maxHeartbeats 800000 in
private lemma sylow3_trichotomy {G : Type*} [Group G] [Finite G] {a : ℕ}
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hG : Nat.card G = 3 * 2 ^ a) :
    (∃ (P : Subgroup G), Nat.card P = 2 ^ a ∧
      ∃ φ : P →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] P)) ∨
    (a ≠ 2 ∧ ∃ (P : Subgroup G), Nat.card P = 2 ^ a ∧
      ∃ α : Multiplicative (ZMod 3) →* MulAut P, α ≠ 1 ∧ Nonempty (G ≃* P ⋊[α] Multiplicative (ZMod 3))) ∨
    (a = 2 ∧ Nonempty (G ≃* alternatingGroup (Fin 4))) ∨
    (a = 3 ∧ Nonempty (G ≃* Equiv.Perm (Fin 4))) ∨
    (a = 4 ∧ ∃ ψ : G →* Equiv.Perm (Fin 4), Function.Surjective ψ ∧ Nat.card ψ.ker = 2) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q⟩ : Nonempty (Sylow 3 G) := inferInstance
  obtain ⟨P0⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hQcard : Nat.card Q = 3 := card_sylow3_of_3_mul_pow2 hG Q
  have hP0card : Nat.card P0 = 2 ^ a := card_sylow2_of_3_mul_pow2 hG P0
  have hcop : (3 : ℕ).Coprime (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
  have hQidx : Q.index = 2 ^ a := by
    have hm := Subgroup.card_mul_index (Q : Subgroup G)
    rw [hQcard, hG] at hm; omega
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 2 ^ a := hQidx ▸ Q.card_dvd_index
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨
      (a = 4 ∧ Nat.card (Sylow 3 G) = 16) := by
    obtain ⟨m, hma, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn3_dvd
    rcases ha with rfl | rfl | rfl <;> (interval_cases m <;> simp_all [Nat.ModEq])
  -- Helper: from normal P of card 2^a and n_3 > 1, get nontrivial P ⋊ C_3
  have mk_n2 : ∀ (P : Subgroup G) [P.Normal], Nat.card P = 2 ^ a → Nat.card (Sylow 3 G) ≠ 1 →
      ∃ α : Multiplicative (ZMod 3) →* MulAut P, α ≠ 1 ∧ Nonempty (G ≃* P ⋊[α] Multiplicative (ZMod 3)) := by
    intro P _ hPcard hn3ne1
    obtain ⟨α0, eG⟩ := semidirect_of_normal_coprime P (Q : Subgroup G)
      (by rw [hPcard, hQcard, hG]; ring) (by rw [hPcard, hQcard]; exact hcop.symm)
    obtain ⟨eQ⟩ := prime_card_mulEquiv_zmod (p := 3) hQcard
    obtain ⟨α, eS⟩ := semidirect_transport α0 (MulEquiv.refl P) eQ
    refine ⟨α, ?_, ⟨eG.trans eS⟩⟩
    intro hα1
    subst hα1
    let e := eG.trans eS
    let R0 : Subgroup (P ⋊[(1 : Multiplicative (ZMod 3) →* MulAut P)] Multiplicative (ZMod 3)) :=
      SemidirectProduct.inr.range
    haveI hR0norm : R0.Normal := by
      constructor; rintro _ ⟨c, rfl⟩ ⟨p, d⟩
      refine ⟨d * c * d⁻¹, ?_⟩
      refine SemidirectProduct.ext ?_ ?_
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, MonoidHom.one_apply, MulAut.one_apply]
        change (1 : P) = p * 1 * p⁻¹; group
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]; rfl
    let R : Subgroup G := R0.comap e.toMonoidHom
    haveI hRnorm : R.Normal := hR0norm.comap e.toMonoidHom
    have hRcard : Nat.card R = 3 := by
      have heR : R ≃ Multiplicative (ZMod 3) :=
        { toFun := fun x => (e x.1).right
          invFun := fun c => ⟨e.symm (SemidirectProduct.inr c), ⟨c, by simp⟩⟩
          left_inv := fun ⟨x, ⟨c, hc⟩⟩ => Subtype.ext (by
            change e.symm (SemidirectProduct.inr (e x).right) = x
            have hc' : SemidirectProduct.inr c = e x := hc
            have hcr : (e x).right = c := by rw [← hc']; rfl
            rw [hcr, hc', e.symm_apply_apply])
          right_inv := fun c => by simp }
      rw [Nat.card_congr heR, Nat.card_eq_fintype_card, card_mult_zmod]
    have hRpg : IsPGroup 3 R := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hRcard)
    obtain ⟨S, hRS⟩ := hRpg.exists_le_sylow
    have hScard : Nat.card S = 3 := card_sylow3_of_3_mul_pow2 hG S
    have hReqS : R = (S : Subgroup G) := sg_eq_of_le_card hRS (by omega)
    haveI hSnorm : (S : Subgroup G).Normal := hReqS ▸ hRnorm
    haveI : Unique (Sylow 3 G) := S.unique_of_normal hSnorm
    exact hn3ne1 Nat.card_unique
  rcases hn3_cases with hn1 | hn4 | ⟨rfl, hn16⟩
  · -- Case n_3 = 1
    left
    haveI : Subsingleton (Sylow 3 G) := subsingleton_of_natCard_le_one (by omega)
    haveI : (Q : Subgroup G).Normal := Q.normal_of_subsingleton
    obtain ⟨φ0, eG⟩ := semidirect_of_normal_coprime (Q : Subgroup G) (P0 : Subgroup G)
      (by rw [hQcard, hP0card, hG]) (by rw [hQcard, hP0card]; exact hcop)
    obtain ⟨eQ⟩ := prime_card_mulEquiv_zmod (p := 3) hQcard
    obtain ⟨φ, eS⟩ := semidirect_transport φ0 eQ (MulEquiv.refl (P0 : Subgroup G))
    exact ⟨(P0 : Subgroup G), hP0card, φ, ⟨eG.trans eS⟩⟩
  · -- Case n_3 = 4: conjugation action on Sylow 3 G ≃ Fin 4
    have eSyl : Sylow 3 G ≃ Fin 4 := Finite.equivFinOfCardEq hn4
    let ψ : G →* Equiv.Perm (Fin 4) :=
      { toFun := fun g => eSyl.permCongr (MulAction.toPermHom G (Sylow 3 G) g)
        map_one' := by ext i; simp
        map_mul' := fun g h => by ext i; simp [MulAction.toPermHom_apply, mul_smul] }
    let K := ψ.ker
    have hK_le : K ≤ Subgroup.normalizer (Q : Set G) := fun k hk => by
      have hfix : k • Q = Q := by
        have h1 := congrArg (fun σ : Equiv.Perm (Fin 4) => eSyl.symm (σ (eSyl Q))) hk
        simpa [ψ, MulAction.toPermHom_apply] using h1
      change ∀ x, x ∈ (Q : Subgroup G) ↔ k * x * k⁻¹ ∈ (Q : Subgroup G)
      intro x
      have h2 := congrArg (fun R : Sylow 3 G => k * x * k⁻¹ ∈ (R : Subgroup G)) hfix
      -- simpler via SetLike.ext_iff
      have hmem : ∀ y, y ∈ ((k • Q : Sylow 3 G) : Subgroup G) ↔ y ∈ (Q : Subgroup G) := fun y => by rw [hfix]
      constructor
      · intro hx
        have : k * x * k⁻¹ ∈ ((k • Q : Sylow 3 G) : Subgroup G) := by
          rw [mem_sylow_smul]; exact ⟨x, hx, rfl⟩
        exact (hmem _).mp this
      · intro hx
        have h3 := (hmem (k * x * k⁻¹)).mpr hx
        rw [mem_sylow_smul] at h3
        rcases h3 with ⟨y, hy, hyk⟩
        have : y = x := by
          calc y = k⁻¹ * (k * y * k⁻¹) * k := by group
            _ = k⁻¹ * (k * x * k⁻¹) * k := by rw [hyk]
            _ = x := by group
        exact this ▸ hy
    have hNQ_card : Nat.card (Subgroup.normalizer (Q : Set G)) = 3 * 2 ^ (a - 2) := by
      have h1 := Subgroup.card_mul_index (Subgroup.normalizer (Q : Set G))
      rw [← Q.card_eq_index_normalizer, hn4, hG] at h1
      rcases ha with rfl | rfl | rfl <;> omega
    have hK_not3 : ¬ (3 ∣ Nat.card K) := by
      intro h3K
      obtain ⟨⟨x, hxK⟩, hxord⟩ := exists_prime_orderOf_dvd_card' 3 h3K
      have hxordG : orderOf x = 3 := by rwa [orderOf_sub_eq] at hxord
      let X : Subgroup G := Subgroup.zpowers x
      have hXcard : Nat.card X = 3 := (Nat.card_zpowers x).trans hxordG
      have hXK : X ≤ K := Subgroup.zpowers_le.mpr hxK
      have hXN : X ≤ Subgroup.normalizer (Q : Set G) := hXK.trans hK_le
      -- X and Q are both Sylow 3-subgroups of N_G(Q), and Q ⊴ N_G(Q), so X = Q!
      let QN : Sylow 3 (Subgroup.normalizer (Q : Set G)) := Q.subtype Subgroup.le_normalizer
      haveI : (QN : Subgroup (Subgroup.normalizer (Q : Set G))).Normal :=
        ⟨fun ⟨x, _⟩ hxQ ⟨g, hgN⟩ => (hgN x).mp hxQ⟩
      haveI : Unique (Sylow 3 (Subgroup.normalizer (Q : Set G))) := QN.unique_of_normal inferInstance
      have hXN_eq : X.subgroupOf (Subgroup.normalizer (Q : Set G)) = QN := by
        have hcardL : Nat.card (X.subgroupOf (Subgroup.normalizer (Q : Set G))) = 3 :=
          (Nat.card_congr
            { toFun := fun y => (⟨y.1.1, y.2⟩ : X)
              invFun := fun y => ⟨⟨y.1, hXN y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }).trans hXcard
        have hXpg : IsPGroup 3 (X.subgroupOf (Subgroup.normalizer (Q : Set G))) :=
          IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hcardL)
        obtain ⟨R, hXR⟩ := hXpg.exists_le_sylow
        rw [Subsingleton.elim R QN] at hXR
        have hcardR : Nat.card QN = 3 :=
          (Nat.card_congr
            { toFun := fun y => (⟨y.1.1, y.2⟩ : Q)
              invFun := fun y => ⟨⟨y.1, Subgroup.le_normalizer y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }).trans hQcard
        exact sg_eq_of_le_card hXR (by omega)
      have hQK : (Q : Subgroup G) ≤ K := fun q hq => by
        have h1 : (⟨q, Subgroup.le_normalizer hq⟩ : Subgroup.normalizer (Q : Set G)) ∈ (QN : Subgroup _) := hq
        rw [← hXN_eq] at h1
        exact hXK h1
      -- Now for any g ∈ G, g Q g⁻¹ ≤ K ≤ N_G(Q), hence g Q g⁻¹ = Q!
      haveI hQnorm : (Q : Subgroup G).Normal := by
        constructor; intro q hq g
        let gQ : Subgroup G := (g • Q : Sylow 3 G)
        have hgQK : gQ ≤ K := fun y hy => by
          rw [mem_sylow_smul] at hy
          rcases hy with ⟨r, hr, rfl⟩
          exact (MonoidHom.normal_ker ψ).conj_mem r (hQK hr) g
        have hgQN : gQ ≤ Subgroup.normalizer (Q : Set G) := hgQK.trans hK_le
        have hgQcard : Nat.card gQ = 3 := by
          rw [← hQcard]
          exact Nat.card_congr
            { toFun := fun y => ⟨g⁻¹ * y.1 * g, by
                have hy := y.2; rw [mem_sylow_smul] at hy
                rcases hy with ⟨r, hr, hrg⟩; rw [← hrg]
                have heq : g⁻¹ * (g * r * g⁻¹) * g = r := by group
                rwa [heq]⟩
              invFun := fun r => ⟨g * r.1 * g⁻¹, by
                rw [mem_sylow_smul]; exact ⟨r.1, r.2, rfl⟩⟩
              left_inv := fun _ => Subtype.ext (by group)
              right_inv := fun _ => Subtype.ext (by group) }
        have hgQpg : IsPGroup 3 (gQ.subgroupOf (Subgroup.normalizer (Q : Set G))) :=
          IsPGroup.of_card (n := 1) (by
            rw [pow_one]
            exact (Nat.card_congr
              { toFun := fun y => (⟨y.1.1, y.2⟩ : gQ)
                invFun := fun y => ⟨⟨y.1, hgQN y.2⟩, y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }).trans hgQcard)
        obtain ⟨R, hR⟩ := hgQpg.exists_le_sylow
        rw [Subsingleton.elim R QN] at hR
        have hmem : g * q * g⁻¹ ∈ gQ := by rw [mem_sylow_smul]; exact ⟨q, hq, rfl⟩
        exact hR (show (⟨g * q * g⁻¹, hgQN hmem⟩ : Subgroup.normalizer (Q : Set G)) ∈ _ from hmem)
      haveI : Unique (Sylow 3 G) := Q.unique_of_normal hQnorm
      have := Nat.card_unique (α := Sylow 3 G)
      omega
    have hKdvd : Nat.card K ∣ 2 ^ (a - 2) := by
      have hd := Subgroup.card_dvd_of_le hK_le
      rw [hNQ_card] at hd
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr hK_not3).symm.dvd_of_dvd_mul_left hd
    have hmul_ψ : Nat.card K * Nat.card ψ.range = 3 * 2 ^ a := by
      have h1 := Subgroup.card_mul_index K
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hG] at h1
      exact h1
    have hrange_dvd24 : Nat.card ψ.range ∣ 24 := by
      have := Subgroup.card_subgroup_dvd_card ψ.range
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 4)), Fintype.card_perm, Fintype.card_fin] at this
      exact this
    have hrange_cases : Nat.card ψ.range = 12 ∨ Nat.card ψ.range = 24 := by
      have hKle : Nat.card K ≤ 2 ^ (a - 2) := Nat.le_of_dvd (Nat.pow_pos (by norm_num)) hKdvd
      have hRle : Nat.card ψ.range ≤ 24 := Nat.le_of_dvd (by norm_num) hrange_dvd24
      have h3R : 3 ∣ Nat.card ψ.range := by
        have h3mul : 3 ∣ Nat.card K * Nat.card ψ.range := ⟨2 ^ a, by linarith⟩
        exact (Nat.prime_three.coprime_iff_not_dvd.mpr hK_not3).dvd_of_dvd_mul_left h3mul
      rcases h3R with ⟨r, hr⟩
      have hKpos : 0 < Nat.card K := Nat.card_pos
      rcases ha with rfl | rfl | rfl
      · have hK1 : Nat.card K = 1 := by omega
        rw [hK1, one_mul] at hmul_ψ
        left; omega
      · have : Nat.card K = 1 ∨ Nat.card K = 2 := by omega
        rcases this with h1 | h2 <;> [right; left] <;> nlinarith
      · obtain ⟨m, hm2, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKdvd
        interval_cases m
        · exfalso; rw [hm] at hmul_ψ; nlinarith
        · right; rw [hm] at hmul_ψ; nlinarith
        · left; rw [hm] at hmul_ψ; nlinarith
    rcases hrange_cases with hR12 | hR24
    · have hReq : ψ.range = alternatingGroup (Fin 4) := s4_index_two_eq_alt ψ.range hR12
      rcases ha with rfl | rfl | rfl
      · right; right; left; refine ⟨rfl, ?_⟩
        have hK1 : Nat.card K = 1 := by nlinarith
        haveI : Subsingleton K := subsingleton_of_natCard_le_one (by omega)
        have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp
          (sg_eq_bot_of_card K (by omega))
        exact ⟨(MulEquiv.ofBijective ψ.rangeRestrict
          ⟨fun x y h => hinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩).trans
          (MulEquiv.subgroupCongr hReq)⟩
      · right; left; refine ⟨by omega, ?_⟩
        let P : Subgroup G := v4Subgroup.comap ψ
        haveI : P.Normal := v4_normal.comap ψ
        have hPcard : Nat.card P = 8 := by
          have hsurjP : ∀ v ∈ v4Subgroup, ∃ g : G, ψ g = v := fun v hv => by
            have : v ∈ ψ.range := by rw [hReq]; exact v4_le_alt hv
            exact this
          let fP : P →* v4Subgroup :=
            { toFun := fun p => ⟨ψ p.1, p.2⟩
              map_one' := Subtype.ext (map_one ψ)
              map_mul' := fun x y => Subtype.ext (map_mul ψ x.1 y.1) }
          have hfPsurj : Function.Surjective fP := fun ⟨v, hv⟩ => by
            rcases hsurjP v hv with ⟨g, hg⟩
            exact ⟨⟨g, show ψ g ∈ v4Subgroup by rw [hg]; exact hv⟩, Subtype.ext hg⟩
          have hfPker : Nat.card fP.ker = Nat.card K :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
                invFun := fun k => ⟨⟨k.1, show ψ k.1 ∈ v4Subgroup by rw [k.2]; exact v4Subgroup.one_mem⟩,
                  Subtype.ext k.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hm := Subgroup.card_mul_index fP.ker
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fP hfPsurj).toEquiv,
            hfPker, v4_card] at hm
          nlinarith
        exact ⟨P, hPcard, mk_n2 P hPcard (by omega)⟩
      · right; left; refine ⟨by omega, ?_⟩
        let P : Subgroup G := v4Subgroup.comap ψ
        haveI : P.Normal := v4_normal.comap ψ
        have hPcard : Nat.card P = 16 := by
          have hsurjP : ∀ v ∈ v4Subgroup, ∃ g : G, ψ g = v := fun v hv => by
            have : v ∈ ψ.range := by rw [hReq]; exact v4_le_alt hv
            exact this
          let fP : P →* v4Subgroup :=
            { toFun := fun p => ⟨ψ p.1, p.2⟩
              map_one' := Subtype.ext (map_one ψ)
              map_mul' := fun x y => Subtype.ext (map_mul ψ x.1 y.1) }
          have hfPsurj : Function.Surjective fP := fun ⟨v, hv⟩ => by
            rcases hsurjP v hv with ⟨g, hg⟩
            exact ⟨⟨g, show ψ g ∈ v4Subgroup by rw [hg]; exact hv⟩, Subtype.ext hg⟩
          have hfPker : Nat.card fP.ker = Nat.card K :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
                invFun := fun k => ⟨⟨k.1, show ψ k.1 ∈ v4Subgroup by rw [k.2]; exact v4Subgroup.one_mem⟩,
                  Subtype.ext k.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hm := Subgroup.card_mul_index fP.ker
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fP hfPsurj).toEquiv,
            hfPker, v4_card] at hm
          nlinarith
        exact ⟨P, hPcard, mk_n2 P hPcard (by omega)⟩
    · -- |ψ.range| = 24 → surjective onto S_4
      have hsurj : Function.Surjective ψ := by
        have htop : ψ.range = ⊤ := sg_eq_top_of_card _ (by
          rw [hR24, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide)
        intro σ
        have : σ ∈ ψ.range := by rw [htop]; trivial
        exact this
      rcases ha with rfl | rfl | rfl
      · have hpos : 0 < Nat.card K := Nat.card_pos
        rw [hR24] at hmul_ψ; omega
      · right; right; right; left; refine ⟨rfl, ?_⟩
        have hK1 : Nat.card K = 1 := by rw [hR24] at hmul_ψ; omega
        have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp
          (sg_eq_bot_of_card K hK1.le)
        exact ⟨MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩
      · right; right; right; right
        have hK2 : Nat.card ψ.ker = 2 := by
          change Nat.card K = 2; rw [hR24] at hmul_ψ; omega
        exact ⟨rfl, ψ, hsurj, hK2⟩
  · -- Case a = 4, n_3 = 16: 32 elements of order 3 leave unique Sylow 2-subgroup of order 16!
    right; left; refine ⟨by omega, ?_⟩
    haveI : Fintype G := Fintype.ofFinite G
    haveI : Fintype (Sylow 3 G) := Fintype.ofFinite _
    let ord3Of : Sylow 3 G → Finset G := fun R => Finset.univ.filter fun g => g ∈ (R : Subgroup G) ∧ g ≠ 1
    have hcard_each : ∀ R : Sylow 3 G, (ord3Of R).card = 2 := fun R => by
      have hRc : Nat.card R = 3 := card_sylow3_of_3_mul_pow2 hG R
      have heq : (ord3Of R).card + 1 = 3 := by
        have h1 : (ord3Of R).card + ({1} : Finset G).card = (Finset.univ.filter fun g : G => g ∈ (R : Subgroup G)).card := by
          rw [← Finset.card_union_of_disjoint (by simp [ord3Of])]
          congr 1; ext g; simp only [ord3Of, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          by_cases hg : g = 1 <;> simp [hg, R.1.one_mem]
        rw [Finset.card_singleton] at h1
        have h2 : (Finset.univ.filter fun g : G => g ∈ (R : Subgroup G)).card = Nat.card R := by
          rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
        omega
      omega
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 3 G)) ord3Of := by
      intro R₁ _ R₂ _ hne
      change Disjoint (ord3Of R₁) (ord3Of R₂)
      rw [Finset.disjoint_left]; intro g hg1 hg2
      simp only [ord3Of, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
      have hinf : (R₁ : Subgroup G) ⊓ (R₂ : Subgroup G) = R₁ := by
        have hd : Nat.card ((R₁ : Subgroup G) ⊓ (R₂ : Subgroup G) : Subgroup G) ∣ 3 := by
          have h1 := Subgroup.card_dvd_of_le (inf_le_left : (R₁ : Subgroup G) ⊓ R₂ ≤ R₁)
          have hRc : Nat.card R₁ = 3 := card_sylow3_of_3_mul_pow2 hG R₁
          rwa [hRc] at h1
        have hne1 : Nat.card ((R₁ : Subgroup G) ⊓ (R₂ : Subgroup G) : Subgroup G) ≠ 1 := fun h1 => by
          haveI : Subsingleton ((R₁ : Subgroup G) ⊓ R₂ : Subgroup G) :=
            subsingleton_of_natCard_le_one (by omega)
          exact hg1.2 (congrArg Subtype.val (Subsingleton.elim (⟨g, hg1.1, hg2.1⟩ : ((R₁ : Subgroup G) ⊓ R₂ : Subgroup G)) 1))
        have h3 := (Nat.prime_three.dvd_iff_eq hne1).mp hd
        have hRc : Nat.card R₁ = 3 := card_sylow3_of_3_mul_pow2 hG R₁
        exact sg_eq_of_le_card inf_le_left (by omega)
      have hle : (R₁ : Subgroup G) ≤ (R₂ : Subgroup G) := hinf ▸ inf_le_right
      have hRc1 : Nat.card R₁ = 3 := card_sylow3_of_3_mul_pow2 hG R₁
      have hRc2 : Nat.card R₂ = 3 := card_sylow3_of_3_mul_pow2 hG R₂
      exact hne (by ext g; exact SetLike.ext_iff.mp (sg_eq_of_le_card hle (by omega)) g)
    let U := Finset.univ.biUnion ord3Of
    have hUcard : U.card = 32 := by
      rw [Finset.card_biUnion hdisj]
      simp_rw [hcard_each]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hn16]; rfl
    have hP0_disj : ∀ (P : Sylow 2 G), Disjoint (Finset.univ.filter fun g : G => g ∈ (P : Subgroup G)) U := by
      intro P; rw [Finset.disjoint_left]; intro g hgP hgU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, ord3Of, Finset.mem_filter] at hgU
      rcases hgU with ⟨R, hgR, hg1⟩
      have hPc : Nat.card P = 16 := card_sylow2_of_3_mul_pow2 hG P
      have hRc : Nat.card R = 3 := card_sylow3_of_3_mul_pow2 hG R
      have hd2 : orderOf g ∣ 16 := hPc ▸ (orderOf_sub_eq (⟨g, hgP⟩ : P) ▸ orderOf_dvd_natCard _)
      have hd3 : orderOf g ∣ 3 := hRc ▸ (orderOf_sub_eq (⟨g, hgR⟩ : R) ▸ orderOf_dvd_natCard _)
      exact hg1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) hd2 hd3))
    haveI : Subsingleton (Sylow 2 G) := ⟨fun P₁ P₂ => by
      have hEqCompl : ∀ P : Sylow 2 G,
          Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G)) = Finset.univ \ U := fun P => by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hP0_disj P⟩) ?_
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, hG, hUcard]
        have hPc : Nat.card P = 16 := card_sylow2_of_3_mul_pow2 hG P
        have : (Finset.univ.filter fun g : G => g ∈ (P : Subgroup G)).card = Nat.card P := by
          rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
        omega
      ext g
      have h := Finset.ext_iff.mp ((hEqCompl P₁).trans (hEqCompl P₂).symm) g
      simpa using h⟩
    haveI : (P0 : Subgroup G).Normal := P0.normal_of_subsingleton
    exact ⟨(P0 : Subgroup G), hP0card, mk_n2 (P0 : Subgroup G) hP0card (by omega)⟩

/-! ### Classification of 2-groups of orders 4, 8, and 16 (fiber-subsingleton covers!) -/

private structure HasCentralV4 (G A : Type*) [Group G] [AddCommGroup A] (α β γ : A) where
  toZ : Multiplicative A →* G
  toZ_inj : Function.Injective toZ
  toZ_cent : ∀ a g, toZ a * g = g * toZ a
  x : G
  y : G
  hx_not : x ∉ toZ.range
  hy_not : y ∉ toZ.range
  hxy_not : x⁻¹ * y ∉ toZ.range
  hx2 : x * x = toZ (Multiplicative.ofAdd α)
  hy2 : y * y = toZ (Multiplicative.ofAdd β)
  hyx : y * x = toZ (Multiplicative.ofAdd γ) * x * y

private def centralV4Eval {K A : Type*} [Group K] [AddCommGroup A] {α β γ : A}
    (E : HasCentralV4 K A α β γ) (s : A × ZMod 2 × ZMod 2) : K :=
  E.toZ (Multiplicative.ofAdd s.1) * E.x ^ s.2.1.val * E.y ^ s.2.2.val

private lemma centralV4_eval_bij {K A : Type*} [Group K] [Finite K] [AddCommGroup A] [Finite A]
    {α β γ : A} (hK : Nat.card K = 4 * Nat.card A) (E : HasCentralV4 K A α β γ) :
    Function.Bijective (centralV4Eval E) := by
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype A := Fintype.ofFinite A
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [← Nat.card_eq_fintype_card (α := K), hK, Fintype.card_prod, Fintype.card_prod,
    ZMod.card, ← Nat.card_eq_fintype_card (α := A)]; ring⟩
  intro ⟨a1, i1, j1⟩ ⟨a2, i2, j2⟩ heq
  dsimp only [centralV4Eval] at heq
  have hZ : E.x ^ i1.val * E.y ^ j1.val * (E.x ^ i2.val * E.y ^ j2.val)⁻¹ ∈ E.toZ.range := by
    refine ⟨Multiplicative.ofAdd (a2 - a1), ?_⟩
    have : E.toZ (Multiplicative.ofAdd a1) * (E.x ^ i1.val * E.y ^ j1.val) =
        E.toZ (Multiplicative.ofAdd a2) * (E.x ^ i2.val * E.y ^ j2.val) := by
      simpa [mul_assoc] using heq
    have h1 : E.toZ (Multiplicative.ofAdd (a2 - a1)) =
        (E.toZ (Multiplicative.ofAdd a1))⁻¹ * E.toZ (Multiplicative.ofAdd a2) := by
      rw [show Multiplicative.ofAdd (a2 - a1) =
        (Multiplicative.ofAdd a1)⁻¹ * Multiplicative.ofAdd a2 by
          apply Multiplicative.toAdd.injective; simp [sub_eq_neg_add], map_mul, map_inv]
    rw [h1]
    calc (E.toZ (Multiplicative.ofAdd a1))⁻¹ * E.toZ (Multiplicative.ofAdd a2)
        = (E.toZ (Multiplicative.ofAdd a1))⁻¹ * (E.toZ (Multiplicative.ofAdd a2) *
            (E.x ^ i2.val * E.y ^ j2.val)) * (E.x ^ i2.val * E.y ^ j2.val)⁻¹ := by group
      _ = (E.toZ (Multiplicative.ofAdd a1))⁻¹ * (E.toZ (Multiplicative.ofAdd a1) *
            (E.x ^ i1.val * E.y ^ j1.val)) * (E.x ^ i2.val * E.y ^ j2.val)⁻¹ := by rw [← this]
      _ = E.x ^ i1.val * E.y ^ j1.val * (E.x ^ i2.val * E.y ^ j2.val)⁻¹ := by group
  have hx_inv_mem : ∀ g, g ∈ E.toZ.range → g⁻¹ ∈ E.toZ.range := fun _ h => E.toZ.range.inv_mem h
  have hx2m : E.x * E.x ∈ E.toZ.range := ⟨_, E.hx2.symm⟩
  have hy2m : E.y * E.y ∈ E.toZ.range := ⟨_, E.hy2.symm⟩
  have hxy_not' : E.x * E.y ∉ E.toZ.range := fun h => E.hxy_not (by
    have := E.toZ.range.mul_mem (hx_inv_mem _ hx2m) h
    simpa [mul_assoc] using this)
  have hyx_not' : E.y * E.x ∉ E.toZ.range := fun h => hxy_not' (by
    rw [E.hyx] at h
    have hγm : E.toZ (Multiplicative.ofAdd γ) ∈ E.toZ.range := ⟨Multiplicative.ofAdd γ, rfl⟩
    have := E.toZ.range.mul_mem (hx_inv_mem _ hγm) h
    simpa [mul_assoc] using this)
  have hinv_not : E.x * E.y⁻¹ ∉ E.toZ.range := fun h => hxy_not' (by
    have := E.toZ.range.mul_mem h hy2m; simpa [mul_assoc] using this)
  have hconj_xy : E.x * E.y * E.x⁻¹ = E.toZ (Multiplicative.ofAdd (-γ)) * E.y := by
    have : E.toZ (Multiplicative.ofAdd γ) * (E.x * E.y * E.x⁻¹) = E.y := by
      calc E.toZ (Multiplicative.ofAdd γ) * (E.x * E.y * E.x⁻¹)
          = (E.toZ (Multiplicative.ofAdd γ) * E.x * E.y) * E.x⁻¹ := by group
        _ = E.y * E.x * E.x⁻¹ := by rw [← E.hyx]
        _ = E.y := by group
    rw [show E.toZ (Multiplicative.ofAdd (-γ)) = (E.toZ (Multiplicative.ofAdd γ))⁻¹ from by rw [← map_inv]; rfl]
    exact eq_inv_mul_of_mul_eq this
  have hij : i1 = i2 ∧ j1 = j2 := by
    rcases zmod2_eq i1 with rfl | rfl <;> rcases zmod2_eq j1 with rfl | rfl <;>
    rcases zmod2_eq i2 with rfl | rfl <;> rcases zmod2_eq j2 with rfl | rfl <;>
      simp only [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, one_mul, mul_one, mul_inv_rev,
        inv_one, mul_inv_cancel] at hZ
    all_goals try exact ⟨rfl, rfl⟩
    all_goals try exact absurd hZ E.hx_not
    all_goals try exact absurd hZ E.hy_not
    all_goals try exact absurd (hx_inv_mem _ hZ) (by simpa using E.hx_not)
    all_goals try exact absurd (hx_inv_mem _ hZ) (by simpa using E.hy_not)
    all_goals try exact absurd hZ hxy_not'
    all_goals try exact absurd (hx_inv_mem _ hZ) (by simpa using hxy_not')
    all_goals try exact absurd hZ hinv_not
    all_goals try exact absurd (hx_inv_mem _ hZ) (by simpa [mul_assoc] using hinv_not)
    all_goals try exact absurd (by simpa [mul_assoc] using E.toZ.range.mul_mem hZ hx2m) hyx_not'
    all_goals try exact absurd (by simpa [mul_assoc] using E.toZ.range.mul_mem (hx_inv_mem _ hZ) hx2m) hyx_not'
    all_goals try exact absurd (by
      rw [hconj_xy] at hZ
      have hm : E.toZ (Multiplicative.ofAdd (-γ)) ∈ E.toZ.range := ⟨Multiplicative.ofAdd (-γ), rfl⟩
      simpa [mul_assoc] using E.toZ.range.mul_mem (hx_inv_mem _ hm) hZ) E.hy_not
    all_goals try exact absurd (by
      have h1 := hx_inv_mem _ hZ
      simp only [mul_inv_rev, inv_inv, ← mul_assoc] at h1
      rw [hconj_xy] at h1
      have hm : E.toZ (Multiplicative.ofAdd (-γ)) ∈ E.toZ.range := ⟨Multiplicative.ofAdd (-γ), rfl⟩
      simpa [mul_assoc] using E.toZ.range.mul_mem (hx_inv_mem _ hm) h1) E.hy_not
  rcases hij with ⟨rfl, rfl⟩
  have ha : E.toZ (Multiplicative.ofAdd a1) = E.toZ (Multiplicative.ofAdd a2) :=
    mul_right_cancel (mul_right_cancel heq)
  exact Prod.ext (Multiplicative.ofAdd.injective (E.toZ_inj ha)) (Prod.ext rfl rfl)

private lemma centralV4_mul_rule {K A : Type*} [Group K] [AddCommGroup A] {α β γ : A}
    (E : HasCentralV4 K A α β γ) (s t : A × ZMod 2 × ZMod 2) :
    centralV4Eval E s * centralV4Eval E t = centralV4Eval E
      (s.1 + t.1 + (if s.2.2 = 1 ∧ t.2.1 = 1 then γ else 0) +
        (if s.2.1 = 1 ∧ t.2.1 = 1 then α else 0) +
        (if s.2.2 = 1 ∧ t.2.2 = 1 then β else 0),
       s.2.1 + t.2.1, s.2.2 + t.2.2) := by
  rcases s with ⟨a1, i1, j1⟩; rcases t with ⟨a2, i2, j2⟩
  dsimp only [centralV4Eval]
  have hadd : ∀ u v : A,
      E.toZ (Multiplicative.ofAdd u) * E.toZ (Multiplicative.ofAdd v) =
      E.toZ (Multiplicative.ofAdd (u + v)) := fun u v => (map_mul E.toZ _ _).symm
  have hxz : ∀ c, E.x * E.toZ c = E.toZ c * E.x := fun c => (E.toZ_cent c E.x).symm
  have hyz : ∀ c, E.y * E.toZ c = E.toZ c * E.y := fun c => (E.toZ_cent c E.y).symm
  have hpull : ∀ (u v : A) (g : K),
      E.toZ (Multiplicative.ofAdd u) * g * E.toZ (Multiplicative.ofAdd v) =
      E.toZ (Multiplicative.ofAdd (u + v)) * g := fun u v g => by
    rw [mul_assoc, ← E.toZ_cent _ g, ← mul_assoc, hadd]
  have h1 : E.toZ (Multiplicative.ofAdd a1) * E.x ^ i1.val * E.y ^ j1.val *
      (E.toZ (Multiplicative.ofAdd a2) * E.x ^ i2.val * E.y ^ j2.val) =
      E.toZ (Multiplicative.ofAdd (a1 + a2)) *
        (E.x ^ i1.val * E.y ^ j1.val * (E.x ^ i2.val * E.y ^ j2.val)) := by
    calc E.toZ (Multiplicative.ofAdd a1) * E.x ^ i1.val * E.y ^ j1.val *
            (E.toZ (Multiplicative.ofAdd a2) * E.x ^ i2.val * E.y ^ j2.val)
        = (E.toZ (Multiplicative.ofAdd a1) * (E.x ^ i1.val * E.y ^ j1.val) *
            E.toZ (Multiplicative.ofAdd a2)) * (E.x ^ i2.val * E.y ^ j2.val) := by group
      _ = _ := by rw [hpull, mul_assoc]
  rw [h1]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq i1 with rfl | rfl <;> rcases zmod2_eq j1 with rfl | rfl <;>
  rcases zmod2_eq i2 with rfl | rfl <;> rcases zmod2_eq j2 with rfl | rfl <;>
    simp only [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, one_mul, mul_one, add_zero, zero_add,
      true_and, false_and, and_false, ite_true, ite_false, zmod2_add_self, h01, not_false_eq_true,
      true_iff, eq_self_iff_true]
  · rw [← mul_assoc]
  · rw [E.hy2, hadd]
  · rw [E.hyx, ← mul_assoc, ← mul_assoc, hadd]
  · calc E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.y * (E.x * E.y))
        = E.toZ (Multiplicative.ofAdd (a1 + a2)) * ((E.y * E.x) * E.y) := by group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2)) * E.toZ (Multiplicative.ofAdd γ) * E.x * (E.y * E.y) := by rw [E.hyx]; group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + γ + β)) * E.x := by rw [hadd, E.hy2, mul_assoc, hxz, ← mul_assoc, hadd]
  · rw [← mul_assoc]
  · rw [E.hx2, hadd]
  · calc E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * (E.x * E.y))
        = E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * E.x) * E.y := by group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + α)) * E.y := by rw [E.hx2, hadd]
  · rw [← mul_assoc]
  · calc E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * E.y * E.y)
        = E.toZ (Multiplicative.ofAdd (a1 + a2)) * E.x * (E.y * E.y) := by group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + β)) * E.x := by rw [E.hy2, mul_assoc, hxz, ← mul_assoc, hadd]
  · calc E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * E.y * E.x)
        = E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * (E.y * E.x)) := by group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * E.toZ (Multiplicative.ofAdd γ)) * E.x * E.y := by rw [E.hyx]; group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + γ)) * (E.x * E.x) * E.y := by rw [hxz, ← mul_assoc, hadd]; group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + γ + α)) * E.y := by rw [E.hx2, hadd]
  · calc E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * E.y * (E.x * E.y))
        = E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * (E.y * E.x)) * E.y := by group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2)) * (E.x * E.toZ (Multiplicative.ofAdd γ)) * (E.x * (E.y * E.y)) := by rw [E.hyx]; group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + γ)) * (E.x * E.x) * E.toZ (Multiplicative.ofAdd β) := by rw [hxz, ← mul_assoc (E.toZ (Multiplicative.ofAdd (a1 + a2))), hadd, E.hy2]; group
      _ = E.toZ (Multiplicative.ofAdd (a1 + a2 + γ + α + β)) := by rw [E.hx2, hadd, hadd]

private lemma centralV4_mulEquiv {G H A : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [AddCommGroup A] [Finite A] {α β γ : A}
    (hG : Nat.card G = 4 * Nat.card A) (hH : Nat.card H = 4 * Nat.card A)
    (EG : HasCentralV4 G A α β γ) (EH : HasCentralV4 H A α β γ) :
    Nonempty (G ≃* H) := by
  let eG := Equiv.ofBijective (centralV4Eval EG) (centralV4_eval_bij hG EG)
  let eH := Equiv.ofBijective (centralV4Eval EH) (centralV4_eval_bij hH EH)
  refine ⟨{ (eG.symm.trans eH) with map_mul' := fun g1 g2 => ?_ }⟩
  obtain ⟨s, rfl⟩ := eG.surjective g1
  obtain ⟨t, rfl⟩ := eG.surjective g2
  show eH (eG.symm (eG s * eG t)) = eH (eG.symm (eG s)) * eH (eG.symm (eG t))
  rw [eG.symm_apply_apply, eG.symm_apply_apply]
  change eH (eG.symm (centralV4Eval EG s * centralV4Eval EG t)) = centralV4Eval EH s * centralV4Eval EH t
  rw [centralV4_mul_rule EG s t, centralV4_mul_rule EH s t]
  exact congrArg eH (eG.symm_apply_apply _)

private lemma exists_involution_outside {P : Type*} [CommGroup P] [Finite P]
    {m : ℕ} (x : P) (hord : orderOf x = 2 * m) (hexp : ∀ g : P, g ^ (2 * m) = 1)
    (H : Subgroup P) (hxH : x ∈ H) (y : P) (hyH : y ∉ H) (hy2 : y * y ∈ Subgroup.zpowers x) :
    ∃ w : P, w ∉ H ∧ w * w = 1 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy2
  have hxk : x ^ ((2 * m) : ℤ) = 1 := by exact_mod_cast hexp x
  have h1 : x ^ (k * m) = 1 := by
    calc x ^ (k * m) = (x ^ k) ^ (m : ℤ) := by rw [zpow_mul]
      _ = (y * y) ^ m := by rw [hk]; norm_cast
      _ = y ^ (2 * m) := by rw [mul_comm, pow_mul, sq]
      _ = 1 := hexp y
  have hdvd : ((2 * m : ℕ) : ℤ) ∣ k * m := by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one]; exact h1
  have hm0 : 0 < m := by
    have hp : 0 < orderOf x := orderOf_pos x; omega
  have h2k : (2 : ℤ) ∣ k := by
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
    have : k * (m : ℤ) = (2 * t) * (m : ℤ) := by push_cast at ht; linarith
    exact mul_right_cancel₀ hm' this
  rcases h2k with ⟨j, rfl⟩
  refine ⟨y * x ^ (-j), ?_, ?_⟩
  · intro hw
    apply hyH
    have : y = (y * x ^ (-j)) * x ^ j := by group
    rw [this]
    exact H.mul_mem hw (H.zpow_mem hxH j)
  · calc (y * x ^ (-j)) * (y * x ^ (-j))
        = (y * y) * (x ^ (-j) * x ^ (-j)) := by rw [mul_mul_mul_comm]
      _ = x ^ (2 * j) * x ^ (-(2 * j)) := by
          rw [← hk, ← zpow_add]; congr 2; ring
      _ = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]

private lemma comm_split_inv {P : Type*} [CommGroup P] [Finite P]
    (H : Subgroup P) (w : P) (hwH : w ∉ H) (hw2 : w * w = 1)
    (hcard : 2 * Nat.card H = Nat.card P) :
    Nonempty (P ≃* H × Multiplicative (ZMod 2)) := by
  let f : H × Multiplicative (ZMod 2) →* P :=
    { toFun := fun p => p.1.1 * w ^ (Multiplicative.toAdd p.2).val
      map_one' := by simp
      map_mul' := fun ⟨a, i⟩ ⟨b, j⟩ => by
        show a.1 * b.1 * w ^ ((Multiplicative.toAdd i + Multiplicative.toAdd j : ZMod 2).val) =
          (a.1 * w ^ (Multiplicative.toAdd i).val) * (b.1 * w ^ (Multiplicative.toAdd j).val)
        rw [mul_mul_mul_comm]
        congr 1
        rcases zmod2_eq (Multiplicative.toAdd i) with hi | hi <;> rcases zmod2_eq (Multiplicative.toAdd j) with hj | hj <;> simp [hi, hj, hw2, zmod2_add_self] }
  have hinj : Function.Injective f := fun ⟨a1, i1⟩ ⟨a2, i2⟩ h => by
    change a1.1 * w ^ (Multiplicative.toAdd i1).val = a2.1 * w ^ (Multiplicative.toAdd i2).val at h
    have hi : Multiplicative.toAdd i1 = Multiplicative.toAdd i2 := by
      rcases zmod2_eq (Multiplicative.toAdd i1) with h1 | h1 <;> rcases zmod2_eq (Multiplicative.toAdd i2) with h2 | h2 <;>
        simp [h1, h2] at h
      · rw [h1, h2]
      · exfalso; apply hwH; have : w = a2.1⁻¹ * a1.1 := eq_inv_mul_of_mul_eq h.symm
        rw [this]; exact H.mul_mem (H.inv_mem a2.2) a1.2
      · exfalso; apply hwH; have : w = a1.1⁻¹ * a2.1 := eq_inv_mul_of_mul_eq h
        rw [this]; exact H.mul_mem (H.inv_mem a1.2) a2.2
      · rw [h1, h2]
    have hi' : i1 = i2 := Multiplicative.toAdd.injective hi
    subst hi'
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  haveI : Fintype P := Fintype.ofFinite P
  haveI : Fintype H := Fintype.ofFinite H
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := H),
                  ← Nat.card_eq_fintype_card (α := P), ← hcard, card_mult_zmod, mul_comm]⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma max_order_in_2group {P : Type*} [Group P] [Finite P] {a : ℕ}
    (hP : Nat.card P = 2 ^ a) :
    ∃ x : P, (∀ g : P, g ^ orderOf x = 1) ∧ ∃ k ≤ a, orderOf x = 2 ^ k := by
  classical
  haveI : Fintype P := Fintype.ofFinite P
  have hne : (Finset.univ : Finset P).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset P) orderOf hne
  have hord_pow : ∀ g : P, ∃ j ≤ a, orderOf g = 2 ^ j := fun g =>
    (Nat.dvd_prime_pow Nat.prime_two).mp (hP ▸ orderOf_dvd_natCard g)
  obtain ⟨k, hka, hxk⟩ := hord_pow x
  refine ⟨x, fun g => ?_, k, hka, hxk⟩
  obtain ⟨j, _, hgj⟩ := hord_pow g
  have hle : 2 ^ j ≤ 2 ^ k := hgj ▸ hxk ▸ hxmax g (Finset.mem_univ g)
  have hjk : j ≤ k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  rw [hxk]; exact orderOf_dvd_iff_pow_eq_one.mp (hgj ▸ Nat.pow_dvd_pow 2 hjk)

private lemma abelian_of_quot_center_cyclic {P : Type*} [Group P]
    (hcyc : IsCyclic (P ⧸ Subgroup.center P)) : ∀ a b : P, a * b = b * a := by
  obtain ⟨q, hq⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center P) q
  intro a b
  obtain ⟨m, hm⟩ := hq (QuotientGroup.mk' (Subgroup.center P) a)
  obtain ⟨n, hn⟩ := hq (QuotientGroup.mk' (Subgroup.center P) b)
  dsimp only at hm hn; rw [← map_zpow] at hm hn
  have hza : (g ^ m)⁻¹ * a ∈ Subgroup.center P := (QuotientGroup.eq.mp hm)
  have hzb : (g ^ n)⁻¹ * b ∈ Subgroup.center P := (QuotientGroup.eq.mp hn)
  let za := (g ^ m)⁻¹ * a
  let zb := (g ^ n)⁻¹ * b
  have ha : a = g ^ m * za := by simp [za]
  have hb : b = g ^ n * zb := by simp [zb]
  rw [ha, hb]
  have hcz_a : ∀ u, za * u = u * za := fun u => (Subgroup.mem_center_iff.mp hza u).symm
  have hcz_b : ∀ u, zb * u = u * zb := fun u => (Subgroup.mem_center_iff.mp hzb u).symm
  calc g ^ m * za * (g ^ n * zb)
      = g ^ m * (za * g ^ n) * zb := by group
    _ = (g ^ m * g ^ n) * (za * zb) := by rw [hcz_a (g ^ n)]; group
    _ = (g ^ n * g ^ m) * (zb * za) := by rw [← zpow_add, add_comm, zpow_add, hcz_a zb]
    _ = g ^ n * (g ^ m * zb) * za := by group
    _ = g ^ n * zb * (g ^ m * za) := by rw [← hcz_b (g ^ m)]; group

-- Order 4 classification
private lemma classify_4 {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 4) :
    Nonempty (P ≃* Multiplicative (ZMod 4)) ∨
    Nonempty (P ≃* (Fin 2 → Multiplicative (ZMod 2))) := by
  obtain ⟨x, hexp, k, hk2, hxk⟩ := max_order_in_2group (a := 2) hP
  interval_cases k
  · right; exact elem_abelian_mulEquiv_pi_zmod2 (d := 2) hP (fun g => by
      have := hexp g; rw [hxk] at this; simp_all)
  · right; exact elem_abelian_mulEquiv_pi_zmod2 (d := 2) hP (fun g => by
      simpa [hxk, sq] using hexp g)
  · left; exact cyclic_card_mulEquiv_zmod (n := 4) hP x (by simpa using hxk)

-- Order 8 abelian classification
private lemma classify_8_abelian {P : Type*} [CommGroup P] [Finite P] (hP : Nat.card P = 8) :
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∨
    Nonempty (P ≃* (Fin 3 → Multiplicative (ZMod 2))) := by
  obtain ⟨x, hexp, k, hk3, hxk⟩ := max_order_in_2group (a := 3) hP
  interval_cases k
  · right; right; exact elem_abelian_mulEquiv_pi_zmod2 (d := 3) hP (fun g => by
      have := hexp g; rw [hxk] at this; simp_all)
  · right; right; exact elem_abelian_mulEquiv_pi_zmod2 (d := 3) hP (fun g => by
      simpa [hxk, sq] using hexp g)
  · right; left
    let H := Subgroup.zpowers x
    have hHcard : Nat.card H = 4 := (Nat.card_zpowers x).trans (by simpa using hxk)
    have hidx : H.index = 2 := by have := Subgroup.card_mul_index H; rw [hHcard, hP] at this; omega
    have ⟨y, hy⟩ : ∃ y : P, y ∉ H := by
      by_contra h; push Not at h
      have : H = ⊤ := eq_top_iff.mpr fun g _ => h g
      have : Nat.card H = 8 := by rw [this, Nat.card_congr Subgroup.topEquiv.toEquiv, hP]
      omega
    have hy2 : y * y ∈ H := by
      have hq : (QuotientGroup.mk y : P ⧸ H) ^ 2 = 1 := by
        have hc : Nat.card (P ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hidx]
        exact hc ▸ pow_card_eq_one'
      rwa [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hq
    obtain ⟨w, hwH, hw2⟩ := exists_involution_outside (m := 2) x (by simpa using hxk)
      (by simpa [hxk] using hexp) H (Subgroup.mem_zpowers x) y hy hy2
    obtain ⟨e1⟩ := comm_split_inv H w hwH hw2 (by omega)
    obtain ⟨eH⟩ := cyclic_card_mulEquiv_zmod (n := 4) hHcard ⟨x, Subgroup.mem_zpowers x⟩
      (by rw [orderOf_sub_eq]; simpa using hxk)
    exact ⟨e1.trans (eH.prodCongr (MulEquiv.refl _))⟩
  · left; exact cyclic_card_mulEquiv_zmod (n := 8) hP x (by simpa using hxk)

-- Helper: extract HasCentralV4 from |P/Z| = 4 non-cyclic
private lemma hasCentralV4_of_quot4 {P A : Type*} [Group P] [Finite P] [AddCommGroup A] [Finite A]
    (eZ : Multiplicative A ≃* Subgroup.center P) (hP : Nat.card P = 4 * Nat.card A)
    (hnonab : ¬ ∀ a b : P, a * b = b * a) :
    ∃ α β γ : A, γ ≠ 0 ∧ γ + γ = 0 ∧ Nonempty (HasCentralV4 P A α β γ) := by
  let Z := Subgroup.center P
  have hZcard : Nat.card Z = Nat.card A := by
    rw [← Nat.card_congr eZ.toEquiv]; exact Nat.card_congr Multiplicative.toAdd
  have hQcard : Nat.card (P ⧸ Z) = 4 := by
    have hm := Subgroup.card_mul_index Z
    rw [Subgroup.index_eq_card, hZcard, hP] at hm
    have hApos : 0 < Nat.card A := Nat.card_pos
    nlinarith
  have hQnotCyc : ¬ IsCyclic (P ⧸ Z) := fun hc => hnonab (abelian_of_quot_center_cyclic hc)
  have hQelem : Nonempty ((P ⧸ Z) ≃* (Fin 2 → Multiplicative (ZMod 2))) := by
    rcases classify_4 hQcard with h4 | he
    · rcases h4 with ⟨e4⟩
      exfalso; apply hQnotCyc
      refine ⟨e4.symm (Multiplicative.ofAdd (1 : ZMod 4)), fun q => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (Multiplicative.ofAdd (1 : ZMod 4)) ^ k = e4 q :=
        ⟨((Multiplicative.toAdd (e4 q)).val : ℤ), by
          apply Multiplicative.toAdd.injective; simp [zpow_natCast]⟩
      exact ⟨k, by dsimp only; rw [← map_zpow, hk, e4.symm_apply_apply]⟩
    · exact he
  obtain ⟨eQ⟩ := hQelem
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z (eQ.symm ![Multiplicative.ofAdd 1, 1])
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Z (eQ.symm ![1, Multiplicative.ofAdd 1])
  let toZ : Multiplicative A →* P := Z.subtype.comp eZ.toMonoidHom
  have htoZ_range : toZ.range = Z := by
    ext g; constructor
    · rintro ⟨a, rfl⟩; exact (eZ a).2
    · intro hg; exact ⟨eZ.symm ⟨g, hg⟩, by simp [toZ]⟩
  have hx_not : x ∉ toZ.range := by
    rw [htoZ_range]; intro hxm
    have h1 : QuotientGroup.mk' Z x = 1 := (QuotientGroup.eq_one_iff x).mpr hxm
    rw [hx] at h1
    have := congrFun (eQ.symm.injective (h1.trans (map_one eQ.symm).symm)) 0
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd this
    revert this; decide
  have hy_not : y ∉ toZ.range := by
    rw [htoZ_range]; intro hym
    have h1 : QuotientGroup.mk' Z y = 1 := (QuotientGroup.eq_one_iff y).mpr hym
    rw [hy] at h1
    have := congrFun (eQ.symm.injective (h1.trans (map_one eQ.symm).symm)) 1
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd this
    revert this; decide
  have hxy_not : x⁻¹ * y ∉ toZ.range := by
    rw [htoZ_range]; intro hm
    have h1 : QuotientGroup.mk' Z x = QuotientGroup.mk' Z y := QuotientGroup.eq.mpr hm
    rw [hx, hy] at h1
    have := congrFun (eQ.symm.injective h1) 0
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd this
    revert this; decide
  have hx2Z : x * x ∈ Z := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul]
    change QuotientGroup.mk' Z x * QuotientGroup.mk' Z x = 1
    rw [hx, ← map_mul]; convert map_one eQ.symm; ext i; fin_cases i <;>
      apply Multiplicative.toAdd.injective <;> decide
  have hy2Z : y * y ∈ Z := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul]
    change QuotientGroup.mk' Z y * QuotientGroup.mk' Z y = 1
    rw [hy, ← map_mul]; convert map_one eQ.symm; ext i; fin_cases i <;>
      apply Multiplicative.toAdd.injective <;> decide
  have hcommZ : y * x * (x * y)⁻¹ ∈ Z := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z (y * x * (x * y)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul, hx, hy, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
    convert map_one eQ.symm; ext i; fin_cases i <;>
      apply Multiplicative.toAdd.injective <;> decide
  let α : A := Multiplicative.toAdd (eZ.symm ⟨x * x, hx2Z⟩)
  let β : A := Multiplicative.toAdd (eZ.symm ⟨y * y, hy2Z⟩)
  let γ : A := Multiplicative.toAdd (eZ.symm ⟨y * x * (x * y)⁻¹, hcommZ⟩)
  have hx2 : x * x = toZ (Multiplicative.ofAdd α) := by simp [α, toZ]
  have hy2 : y * y = toZ (Multiplicative.ofAdd β) := by simp [β, toZ]
  have hyx : y * x = toZ (Multiplicative.ofAdd γ) * x * y := by
    have h : toZ (Multiplicative.ofAdd γ) = y * x * (x * y)⁻¹ := by simp [γ, toZ]
    rw [h]; group
  have hcent : ∀ a g, toZ a * g = g * toZ a := fun a g =>
    (Subgroup.mem_center_iff.mp (eZ a).2 g).symm
  have hγ_ne : γ ≠ 0 := by
    intro hγ0
    rw [hγ0, ofAdd_zero, map_one, one_mul] at hyx
    apply hnonab
    -- Every element is z * x^i * y^j, and x commutes with y!
    have hgen : ∀ g : P, ∃ z ∈ Z, ∃ i j : ZMod 2, g = z * x ^ i.val * y ^ j.val := fun g => by
      let v := eQ (QuotientGroup.mk' Z g)
      refine ⟨g * (x ^ (Multiplicative.toAdd (v 0)).val * y ^ (Multiplicative.toAdd (v 1)).val)⁻¹,
        ?_, Multiplicative.toAdd (v 0), Multiplicative.toAdd (v 1), by group⟩
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' Z _ = 1
      simp only [map_mul, map_inv, map_pow, hx, hy]
      apply eQ.injective
      rw [map_mul eQ, map_inv eQ, map_mul eQ, map_pow eQ, map_pow eQ,
          eQ.apply_symm_apply, eQ.apply_symm_apply, map_one eQ]
      ext i; fin_cases i
      · change Multiplicative.toAdd (v 0 * ((![Multiplicative.ofAdd (1 : ZMod 2), 1] 0) ^ (Multiplicative.toAdd (v 0)).val *
            (![1, Multiplicative.ofAdd (1 : ZMod 2)] 0) ^ (Multiplicative.toAdd (v 1)).val)⁻¹) = 0
        rcases zmod2_eq (Multiplicative.toAdd (v 0)) with h | h <;> simp [h, zmod2_add_self]
      · change Multiplicative.toAdd (v 1 * ((![Multiplicative.ofAdd (1 : ZMod 2), 1] 1) ^ (Multiplicative.toAdd (v 0)).val *
            (![1, Multiplicative.ofAdd (1 : ZMod 2)] 1) ^ (Multiplicative.toAdd (v 1)).val)⁻¹) = 0
        rcases zmod2_eq (Multiplicative.toAdd (v 1)) with h | h <;> simp [h, zmod2_add_self]
    intro a b
    obtain ⟨za, hza, ia, ja, rfl⟩ := hgen a
    obtain ⟨zb, hzb, ib, jb, rfl⟩ := hgen b
    have hca : ∀ u, za * u = u * za := fun u => (Subgroup.mem_center_iff.mp hza u).symm
    have hcb : ∀ u, zb * u = u * zb := fun u => (Subgroup.mem_center_iff.mp hzb u).symm
    have hxy_pow : ∀ m n : ℕ, y ^ m * x ^ n = x ^ n * y ^ m := fun m n =>
      (Commute.pow_pow hyx m n)
    calc za * x ^ ia.val * y ^ ja.val * (zb * x ^ ib.val * y ^ jb.val)
        = za * x ^ ia.val * (y ^ ja.val * zb) * x ^ ib.val * y ^ jb.val := by group
      _ = za * (x ^ ia.val * zb) * y ^ ja.val * x ^ ib.val * y ^ jb.val := by rw [← hcb (y ^ ja.val)]; group
      _ = (za * zb) * (x ^ ia.val * (y ^ ja.val * x ^ ib.val) * y ^ jb.val) := by rw [← hcb (x ^ ia.val)]; group
      _ = (zb * za) * ((x ^ ia.val * x ^ ib.val) * (y ^ ja.val * y ^ jb.val)) := by rw [hca zb, hxy_pow]; group
      _ = (zb * za) * ((x ^ ib.val * x ^ ia.val) * (y ^ jb.val * y ^ ja.val)) := by
            rw [← pow_add x, add_comm ia.val ib.val, pow_add x, ← pow_add y, add_comm ja.val jb.val, pow_add y]
      _ = (zb * za) * (x ^ ib.val * (y ^ jb.val * x ^ ia.val) * y ^ ja.val) := by rw [hxy_pow]; group
      _ = zb * (za * x ^ ib.val) * y ^ jb.val * x ^ ia.val * y ^ ja.val := by group
      _ = zb * x ^ ib.val * (za * y ^ jb.val) * x ^ ia.val * y ^ ja.val := by rw [hca (x ^ ib.val)]; group
      _ = zb * x ^ ib.val * y ^ jb.val * (za * x ^ ia.val * y ^ ja.val) := by rw [hca (y ^ jb.val)]; group
  have hγ2 : γ + γ = 0 := by
    have h1 : y * (x * x) = toZ (Multiplicative.ofAdd (γ + γ)) * (x * x) * y := by
      calc y * (x * x) = (y * x) * x := by group
        _ = toZ (Multiplicative.ofAdd γ) * x * (y * x) := by
          conv_lhs => rw [hyx]
          group
        _ = toZ (Multiplicative.ofAdd γ) * x * (toZ (Multiplicative.ofAdd γ) * x * y) := by rw [hyx]
        _ = (toZ (Multiplicative.ofAdd γ) * toZ (Multiplicative.ofAdd γ)) * (x * x) * y := by
            calc toZ (Multiplicative.ofAdd γ) * x * (toZ (Multiplicative.ofAdd γ) * x * y)
                = toZ (Multiplicative.ofAdd γ) * (x * toZ (Multiplicative.ofAdd γ)) * x * y := by group
              _ = toZ (Multiplicative.ofAdd γ) * (toZ (Multiplicative.ofAdd γ) * x) * x * y := by rw [← hcent]
              _ = (toZ (Multiplicative.ofAdd γ) * toZ (Multiplicative.ofAdd γ)) * (x * x) * y := by group
        _ = toZ (Multiplicative.ofAdd (γ + γ)) * (x * x) * y := by rw [← map_mul]; rfl
    have h2 : y * (x * x) = (x * x) * y := by rw [hx2, hcent]
    rw [h2] at h1
    have h3 : toZ (Multiplicative.ofAdd (γ + γ)) = 1 := by
      have h1' : toZ (Multiplicative.ofAdd (γ + γ)) * (x * x) = 1 * (x * x) := by
        rw [one_mul]; exact mul_right_cancel h1.symm
      exact mul_right_cancel h1'
    exact Multiplicative.ofAdd.injective (Z.subtype_injective.comp eZ.injective (h3.trans (map_one toZ).symm))
  exact ⟨α, β, γ, hγ_ne, hγ2, ⟨{
    toZ := toZ
    toZ_inj := Z.subtype_injective.comp eZ.injective
    toZ_cent := hcent
    x := x, y := y, hx_not := hx_not, hy_not := hy_not, hxy_not := hxy_not
    hx2 := hx2, hy2 := hy2, hyx := hyx
  }⟩⟩

-- Swap x, y in HasCentralV4 (when 2γ = 0)
private def centralV4_swap {G A : Type*} [Group G] [AddCommGroup A] {α β γ : A}
    (hγ2 : γ + γ = 0) (E : HasCentralV4 G A α β γ) : HasCentralV4 G A β α γ where
  toZ := E.toZ
  toZ_inj := E.toZ_inj
  toZ_cent := E.toZ_cent
  x := E.y
  y := E.x
  hx_not := E.hy_not
  hy_not := E.hx_not
  hxy_not := fun h => E.hxy_not (by simpa using E.toZ.range.inv_mem h)
  hx2 := E.hy2
  hy2 := E.hx2
  hyx := by
    have h1 := congrArg (E.toZ (Multiplicative.ofAdd γ) * ·) E.hyx
    simp only [← mul_assoc, ← map_mul] at h1
    have h0 : Multiplicative.ofAdd γ * Multiplicative.ofAdd γ = 1 :=
      Multiplicative.toAdd.injective (by simpa using hγ2)
    rw [h0, map_one, one_mul] at h1
    rw [mul_assoc] at h1 ⊢
    exact h1.symm

-- Replace x by x * y in HasCentralV4 (when 2γ = 0): (α, β, γ) ↦ (α + β + γ, β, γ)
private def centralV4_shearX {G A : Type*} [Group G] [AddCommGroup A] {α β γ : A}
    (E : HasCentralV4 G A α β γ) : HasCentralV4 G A (α + β + γ) β γ where
  toZ := E.toZ
  toZ_inj := E.toZ_inj
  toZ_cent := E.toZ_cent
  x := E.x * E.y
  y := E.y
  hx_not := fun h => E.hxy_not (by
    have hx2m : E.x * E.x ∈ E.toZ.range := ⟨_, E.hx2.symm⟩
    have := E.toZ.range.mul_mem (E.toZ.range.inv_mem hx2m) h
    simpa [mul_assoc] using this)
  hy_not := E.hy_not
  hxy_not := fun h => E.hx_not (by
    have hm : E.y⁻¹ * (E.x * E.y) ∈ E.toZ.range := by simpa [mul_assoc] using E.toZ.range.inv_mem h
    have hm2 := E.toZ.range.mul_mem ⟨Multiplicative.ofAdd γ, rfl⟩ hm
    have heq : E.toZ (Multiplicative.ofAdd γ) * (E.y⁻¹ * (E.x * E.y)) = E.x := by
      calc E.toZ (Multiplicative.ofAdd γ) * (E.y⁻¹ * (E.x * E.y))
          = (E.toZ (Multiplicative.ofAdd γ) * E.y⁻¹) * E.x * E.y := by group
        _ = E.y⁻¹ * (E.toZ (Multiplicative.ofAdd γ) * E.x * E.y) := by rw [E.toZ_cent]; group
        _ = E.y⁻¹ * (E.y * E.x) := by rw [← E.hyx]
        _ = E.x := by group
    rwa [heq] at hm2)
  hx2 := by
    calc E.x * E.y * (E.x * E.y)
        = E.x * (E.y * E.x) * E.y := by group
      _ = E.x * (E.toZ (Multiplicative.ofAdd γ) * E.x * E.y) * E.y := by rw [E.hyx]
      _ = E.toZ (Multiplicative.ofAdd γ) * (E.x * E.x) * (E.y * E.y) := by
          rw [← mul_assoc E.x, ← mul_assoc E.x, ← E.toZ_cent _ E.x]; group
      _ = E.toZ (Multiplicative.ofAdd (α + β + γ)) := by
          rw [E.hx2, E.hy2, ← map_mul, ← map_mul]
          congr 1; apply Multiplicative.toAdd.injective; simp [add_comm, add_left_comm, add_assoc]
  hy2 := E.hy2
  hyx := by
    calc E.y * (E.x * E.y) = (E.y * E.x) * E.y := by group
      _ = E.toZ (Multiplicative.ofAdd γ) * (E.x * E.y) * E.y := by rw [E.hyx]; group

-- Shift x by toZ(z) in HasCentralV4: (α, β, γ) ↦ (α + z + z, β, γ)
private def centralV4_shiftX {G A : Type*} [Group G] [AddCommGroup A] {α β γ : A}
    (E : HasCentralV4 G A α β γ) (z : A) : HasCentralV4 G A (α + z + z) β γ where
  toZ := E.toZ
  toZ_inj := E.toZ_inj
  toZ_cent := E.toZ_cent
  x := E.x * E.toZ (Multiplicative.ofAdd z)
  y := E.y
  hx_not := fun h => E.hx_not (by
    have := E.toZ.range.mul_mem h (E.toZ.range.inv_mem ⟨Multiplicative.ofAdd z, rfl⟩)
    simpa [mul_assoc] using this)
  hy_not := E.hy_not
  hxy_not := fun h => E.hxy_not (by
    have hm := E.toZ.range.mul_mem ⟨Multiplicative.ofAdd z, rfl⟩ h
    have heq : E.toZ (Multiplicative.ofAdd z) * ((E.x * E.toZ (Multiplicative.ofAdd z))⁻¹ * E.y) = E.x⁻¹ * E.y := by
      rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rwa [heq] at hm)
  hx2 := by
    calc E.x * E.toZ (Multiplicative.ofAdd z) * (E.x * E.toZ (Multiplicative.ofAdd z))
        = (E.x * E.x) * E.toZ (Multiplicative.ofAdd z) * E.toZ (Multiplicative.ofAdd z) := by
          simp only [mul_assoc]; rw [E.toZ_cent]; group
      _ = E.toZ (Multiplicative.ofAdd (α + z + z)) := by
          rw [E.hx2, ← map_mul, ← map_mul]; rfl
  hy2 := E.hy2
  hyx := by
    calc E.y * (E.x * E.toZ (Multiplicative.ofAdd z))
        = (E.y * E.x) * E.toZ (Multiplicative.ofAdd z) := by group
      _ = E.toZ (Multiplicative.ofAdd γ) * (E.x * E.toZ (Multiplicative.ofAdd z)) * E.y := by
          rw [E.hyx, mul_assoc (E.toZ (Multiplicative.ofAdd γ) * E.x), ← E.toZ_cent _ E.y]; group

-- Apply AddAut σ to A in HasCentralV4
private def centralV4_mapA {G A : Type*} [Group G] [AddCommGroup A] {α β γ : A}
    (E : HasCentralV4 G A α β γ) (σ : AddAut A) : HasCentralV4 G A (σ α) (σ β) (σ γ) where
  toZ := E.toZ.comp
    { toFun := fun a => Multiplicative.ofAdd (σ.symm (Multiplicative.toAdd a))
      map_one' := by simp
      map_mul' := fun a b => by apply Multiplicative.toAdd.injective; exact map_add σ.symm _ _ }
  toZ_inj := fun a b h => Multiplicative.toAdd.injective (σ.symm.injective
    (Multiplicative.ofAdd.injective (E.toZ_inj h)))
  toZ_cent := fun a g => E.toZ_cent _ g
  x := E.x
  y := E.y
  hx_not := fun ⟨a, ha⟩ => E.hx_not ⟨_, ha⟩
  hy_not := fun ⟨a, ha⟩ => E.hy_not ⟨_, ha⟩
  hxy_not := fun ⟨a, ha⟩ => E.hxy_not ⟨_, ha⟩
  hx2 := by simpa using E.hx2
  hy2 := by simpa using E.hy2
  hyx := by simpa using E.hyx

private lemma centralV4_nonab {G A : Type*} [Group G] [AddCommGroup A] {α β γ : A}
    (hγ : γ ≠ 0) (E : HasCentralV4 G A α β γ) : ¬ ∀ g : G, g * g = 1 := fun hsq => by
  have hinv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (hsq g)
  have hcomm : E.y * E.x = E.x * E.y := by
    have := hinv (E.x * E.y); rw [mul_inv_rev, hinv, hinv] at this; exact this
  have hhyx := E.hyx
  rw [hcomm] at hhyx
  have h1 : E.toZ (Multiplicative.ofAdd γ) = 1 := by
    have h1' : E.toZ (Multiplicative.ofAdd γ) * E.x = 1 * E.x := by
      rw [one_mul]; exact mul_right_cancel hhyx.symm
    exact mul_right_cancel h1'
  exact hγ (Multiplicative.ofAdd.injective (E.toZ_inj (h1.trans (map_one E.toZ).symm)))

-- Order 8 non-abelian classification: D8 = (0,0,1), Q8 = (1,1,1) over ZMod 2
private lemma classify_8_nonab {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 8)
    (hnonab : ¬ ∀ a b : P, a * b = b * a) :
    Nonempty (HasCentralV4 P (ZMod 2) 0 0 1) ∨ Nonempty (HasCentralV4 P (ZMod 2) 1 1 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 P := IsPGroup.of_card (n := 3) hP
  haveI : Nontrivial P := nontrivial_of_one_lt_natCard (by omega)
  haveI : Nontrivial (Subgroup.center P) := hpg.center_nontrivial
  have hZcard : Nat.card (Subgroup.center P) = 2 := by
    have hd : Nat.card (Subgroup.center P) ∣ 2 ^ 3 := by
      have := Subgroup.card_subgroup_dvd_card (Subgroup.center P); rwa [hP] at this
    have hgt : 1 < Nat.card (Subgroup.center P) := one_lt_natCard_of_nontrivial
    obtain ⟨m, hm3, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    interval_cases m
    · omega
    · exact hm
    · exfalso; apply hnonab; apply abelian_of_quot_center_cyclic
      apply isCyclic_of_prime_card (p := 2)
      have := Subgroup.card_mul_index (Subgroup.center P)
      rw [Subgroup.index_eq_card, hm, hP] at this; omega
    · exfalso; apply hnonab; intro a b
      have htop : Subgroup.center P = ⊤ := sg_eq_top_of_card _ (by rw [hm, hP]; norm_num)
      exact (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  obtain ⟨eZ⟩ := prime_card_mulEquiv_zmod (p := 2) hZcard
  obtain ⟨α, β, γ, hγne, _, ⟨E⟩⟩ := hasCentralV4_of_quot4 eZ.symm (by rw [hP]; simp [Nat.card_eq_fintype_card, ZMod.card]) hnonab
  have hγ1 : γ = 1 := by
    rcases zmod2_eq γ with rfl | rfl
    · exact absurd rfl hγne
    · rfl
  subst hγ1
  have h2 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
  have h101 : (1 : ZMod 2) + 0 + 1 = 0 := by rw [add_zero, h2]
  rcases zmod2_eq α with rfl | rfl <;> rcases zmod2_eq β with rfl | rfl
  · exact Or.inl ⟨E⟩
  · exact Or.inl ⟨h101 ▸ centralV4_shearX (centralV4_swap h2 E)⟩
  · exact Or.inl ⟨h101 ▸ centralV4_shearX E⟩
  · exact Or.inr ⟨E⟩

-- Cyclic index-2 structure for order 16 (D16, Q16, SD16)
private structure HasCyc8Ext (G : Type*) [Group G] (k r : ℕ) where
  x : G
  y : G
  hx_ord : orderOf x = 8
  hy_not : y ∉ Subgroup.zpowers x
  hy2 : y * y = x ^ r
  hyx : y * x = x ^ k * y

private def cyc8ExtEval {K : Type*} [Group K] {k r : ℕ} (E : HasCyc8Ext K k r)
    (s : Fin 8 × Fin 2) : K :=
  E.x ^ s.1.val * E.y ^ s.2.val

private lemma cyc8Ext_eval_bij {K : Type*} [Group K] [Finite K] {k r : ℕ}
    (hK : Nat.card K = 16) (E : HasCyc8Ext K k r) :
    Function.Bijective (cyc8ExtEval E) := by
  haveI : Fintype K := Fintype.ofFinite K
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [← Nat.card_eq_fintype_card (α := K), hK]; decide⟩
  intro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
  dsimp only [cyc8ExtEval] at heq
  have hj : j1 = j2 := by
    fin_cases j1 <;> fin_cases j2 <;> simp at heq
    · rfl
    · exfalso; apply E.hy_not
      have : E.y = (E.x ^ i2.val)⁻¹ * E.x ^ i1.val := eq_inv_mul_of_mul_eq heq.symm
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    · exfalso; apply E.hy_not
      have : E.y = (E.x ^ i1.val)⁻¹ * E.x ^ i2.val := eq_inv_mul_of_mul_eq heq
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    · rfl
  subst hj
  have hx := mul_right_cancel heq
  have hmod : i1.val ≡ i2.val [MOD 8] := by
    have := pow_eq_pow_iff_modEq.mp hx; rwa [E.hx_ord] at this
  exact Prod.ext (Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] using hmod)) rfl

private lemma cyc8Ext_mul_rule {K : Type*} [Group K] {k r : ℕ} (E : HasCyc8Ext K k r)
    (s t : Fin 8 × Fin 2) :
    cyc8ExtEval E s * cyc8ExtEval E t = cyc8ExtEval E
      (⟨(s.1.val + (if s.2.val = 1 then k * t.1.val else t.1.val) +
          if s.2.val = 1 ∧ t.2.val = 1 then r else 0) % 8, Nat.mod_lt _ (by norm_num)⟩,
       ⟨(s.2.val + t.2.val) % 2, Nat.mod_lt _ (by norm_num)⟩) := by
  rcases s with ⟨i1, j1⟩; rcases t with ⟨i2, j2⟩
  have hx8 : ∀ n : ℕ, E.x ^ (n % 8) = E.x ^ n := fun n => by
    rw [pow_eq_pow_iff_modEq, E.hx_ord]; exact Nat.mod_modEq n 8
  have hyx_pow : ∀ n : ℕ, E.y * E.x ^ n = E.x ^ (k * n) * E.y := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc E.y * E.x ^ (n + 1) = (E.y * E.x ^ n) * E.x := by rw [pow_succ, mul_assoc]
        _ = E.x ^ (k * n) * (E.y * E.x) := by rw [ih, mul_assoc]
        _ = E.x ^ (k * n) * (E.x ^ k * E.y) := by rw [E.hyx]
        _ = E.x ^ (k * (n + 1)) * E.y := by rw [← mul_assoc, ← pow_add, mul_add, mul_one]
  dsimp only [cyc8ExtEval]
  rw [hx8]
  fin_cases j1 <;> fin_cases j2 <;> simp [← pow_add, mul_assoc]
  · rw [← mul_assoc, ← pow_add]
  · rw [hyx_pow, ← mul_assoc, ← pow_add]
  · calc E.x ^ i1.val * (E.y * (E.x ^ i2.val * E.y))
        = E.x ^ i1.val * ((E.y * E.x ^ i2.val) * E.y) := by group
      _ = E.x ^ i1.val * (E.x ^ (k * i2.val) * (E.y * E.y)) := by rw [hyx_pow, mul_assoc]
      _ = E.x ^ (i1.val + k * i2.val + r) := by rw [E.hy2, ← mul_assoc, ← pow_add, ← pow_add]

private lemma cyc8Ext_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : Nat.card G = 16) (hH : Nat.card H = 16) {k r : ℕ}
    (EG : HasCyc8Ext G k r) (EH : HasCyc8Ext H k r) : Nonempty (G ≃* H) := by
  let eG := Equiv.ofBijective (cyc8ExtEval EG) (cyc8Ext_eval_bij hG EG)
  let eH := Equiv.ofBijective (cyc8ExtEval EH) (cyc8Ext_eval_bij hH EH)
  refine ⟨{ (eG.symm.trans eH) with map_mul' := fun g1 g2 => ?_ }⟩
  obtain ⟨s, rfl⟩ := eG.surjective g1
  obtain ⟨t, rfl⟩ := eG.surjective g2
  show eH (eG.symm (eG s * eG t)) = eH (eG.symm (eG s)) * eH (eG.symm (eG t))
  rw [eG.symm_apply_apply, eG.symm_apply_apply]
  change eH (eG.symm (cyc8ExtEval EG s * cyc8ExtEval EG t)) = cyc8ExtEval EH s * cyc8ExtEval EH t
  rw [cyc8Ext_mul_rule EG s t, cyc8Ext_mul_rule EH s t]
  exact congrArg eH (eG.symm_apply_apply _)

-- Order 16 abelian classification (5 classes)
private lemma classify_16_abelian {P : Type*} [CommGroup P] [Finite P] (hP : Nat.card P = 16) :
    Nonempty (P ≃* Multiplicative (ZMod 16)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
    Nonempty (P ≃* (Fin 4 → Multiplicative (ZMod 2))) := by
  obtain ⟨x, hexp, k, hk4, hxk⟩ := max_order_in_2group (a := 4) hP
  interval_cases k
  · right; right; right; right
    exact elem_abelian_mulEquiv_pi_zmod2 (d := 4) hP (fun g => by
      have := hexp g; rw [hxk] at this; simp_all)
  · right; right; right; right
    exact elem_abelian_mulEquiv_pi_zmod2 (d := 4) hP (fun g => by simpa [hxk, sq] using hexp g)
  · -- max order = 4: Q = P / ⟨x⟩ has card 4
    let H := Subgroup.zpowers x
    have hHcard : Nat.card H = 4 := (Nat.card_zpowers x).trans (by simpa using hxk)
    have hQcard : Nat.card (P ⧸ H) = 4 := by
      have hm := Subgroup.card_mul_index H
      rw [Subgroup.index_eq_card, hHcard, hP] at hm; omega
    have hord4 : orderOf x = 4 := by simpa using hxk
    have hexp4 : ∀ g : P, g ^ 4 = 1 := by simpa [hxk] using hexp
    rcases classify_4 hQcard with hQ4 | hQ22
    · -- C_4 × C_4
      rcases hQ4 with ⟨eQ4⟩
      right; right; left
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective H (eQ4.symm (Multiplicative.ofAdd (1 : ZMod 4)))
      let f : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) →* P :=
        { toFun := fun p => x ^ (Multiplicative.toAdd p.1).val * y ^ (Multiplicative.toAdd p.2).val
          map_one' := by simp
          map_mul' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
            show x ^ (Multiplicative.toAdd a1 + Multiplicative.toAdd a2 : ZMod 4).val *
              y ^ (Multiplicative.toAdd b1 + Multiplicative.toAdd b2 : ZMod 4).val =
              (x ^ (Multiplicative.toAdd a1).val * y ^ (Multiplicative.toAdd b1).val) *
              (x ^ (Multiplicative.toAdd a2).val * y ^ (Multiplicative.toAdd b2).val)
            rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
            congr 1
            · rw [ZMod.val_add, pow_eq_pow_iff_modEq, hord4]; exact Nat.mod_modEq _ _
            · rw [ZMod.val_add]
              conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd b1).val + (Multiplicative.toAdd b2).val) 4,
                pow_add, pow_mul, hexp4 y, one_pow, one_mul] }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_one]
        rintro ⟨a, b⟩ hab
        change x ^ (Multiplicative.toAdd a).val * y ^ (Multiplicative.toAdd b).val = 1 at hab
        have hq := congrArg (QuotientGroup.mk' H) hab
        have hx1 : QuotientGroup.mk' H x = 1 := (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_zpowers x)
        rw [map_mul, map_pow, map_pow, map_one, hx1, one_pow, one_mul, hy, ← map_pow] at hq
        have hb0 : Multiplicative.toAdd b = 0 := by
          have := eQ4.symm.injective (hq.trans (map_one eQ4.symm).symm)
          have h2 : (Multiplicative.toAdd b).val • (1 : ZMod 4) = 0 := congrArg Multiplicative.toAdd this
          simpa using h2
        have hb1 : b = 1 := Multiplicative.toAdd.injective hb0
        subst hb1
        have hab' : x ^ (Multiplicative.toAdd a).val = 1 := by simpa using hab
        have ha0 : (Multiplicative.toAdd a).val = 0 := by
          have hd : 4 ∣ (Multiplicative.toAdd a).val := by
            have h := orderOf_dvd_of_pow_eq_one hab'; rwa [hord4] at h
          have hlt := ZMod.val_lt (Multiplicative.toAdd a)
          omega
        exact Prod.ext (Multiplicative.toAdd.injective (ZMod.val_injective 4 ha0)) rfl
      haveI : Fintype P := Fintype.ofFinite P
      have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [← Nat.card_eq_fintype_card (α := P), hP]; simp [Fintype.card_prod, ZMod.card]⟩
      exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
    · -- C_4 × C_2 × C_2
      rcases hQ22 with ⟨eQ22⟩
      right; right; right; left
      have hsqH : ∀ g : P, g * g ∈ H := fun g => by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' H (g * g) = 1
        rw [map_mul]; apply eQ22.injective; rw [map_mul, map_one]
        ext i
        change Multiplicative.toAdd (eQ22 (QuotientGroup.mk' H g) i) +
            Multiplicative.toAdd (eQ22 (QuotientGroup.mk' H g) i) = 0
        exact zmod2_add_self _
      have ⟨y1, hy1⟩ : ∃ g : P, g ∉ H := by
        by_contra h; push Not at h
        have : H = ⊤ := eq_top_iff.mpr fun g _ => h g
        have : Nat.card H = 16 := by rw [this, Nat.card_congr Subgroup.topEquiv.toEquiv, hP]
        omega
      obtain ⟨w1, hw1H, hw12⟩ := exists_involution_outside (m := 2) x hord4 hexp4 H (Subgroup.mem_zpowers x) y1 hy1 (hsqH y1)
      let H1 : Subgroup P := H ⊔ Subgroup.zpowers w1
      have hH1_card : Nat.card H1 = 8 := by
        let f1 : H × Multiplicative (ZMod 2) →* H1 :=
          { toFun := fun p => ⟨p.1.1 * w1 ^ (Multiplicative.toAdd p.2).val,
              H1.mul_mem (Subgroup.mem_sup_left p.1.2)
                (Subgroup.pow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers w1)) _)⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun ⟨a, i⟩ ⟨b, j⟩ => Subtype.ext (by
              show a.1 * b.1 * w1 ^ (Multiplicative.toAdd i + Multiplicative.toAdd j : ZMod 2).val =
                (a.1 * w1 ^ (Multiplicative.toAdd i).val) * (b.1 * w1 ^ (Multiplicative.toAdd j).val)
              rw [mul_mul_mul_comm]; congr 1
              rcases zmod2_eq (Multiplicative.toAdd i) with hi | hi <;> rcases zmod2_eq (Multiplicative.toAdd j) with hj | hj <;> simp [hi, hj, hw12, zmod2_add_self]) }
        have hf1_inj : Function.Injective f1 := fun ⟨a1, i1⟩ ⟨a2, i2⟩ h => by
          have he := congrArg Subtype.val h
          dsimp only [f1, MonoidHom.coe_mk, OneHom.coe_mk] at he
          have hi : Multiplicative.toAdd i1 = Multiplicative.toAdd i2 := by
            rcases zmod2_eq (Multiplicative.toAdd i1) with h1 | h1 <;> rcases zmod2_eq (Multiplicative.toAdd i2) with h2 | h2 <;>
              simp [h1, h2] at he
            · rw [h1, h2]
            · exfalso; apply hw1H; rw [eq_inv_mul_of_mul_eq he.symm]; exact H.mul_mem (H.inv_mem a2.2) a1.2
            · exfalso; apply hw1H; rw [eq_inv_mul_of_mul_eq he]; exact H.mul_mem (H.inv_mem a1.2) a2.2
            · rw [h1, h2]
          have hi' := Multiplicative.toAdd.injective hi; subst hi'
          exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
        have hf1_surj : Function.Surjective f1 := fun ⟨g, hg⟩ => by
          have : g ∈ f1.range.map H1.subtype := by
            have hle : H1 ≤ f1.range.map H1.subtype := sup_le
              (fun h hh => ⟨⟨h, Subgroup.mem_sup_left hh⟩, ⟨(⟨h, hh⟩, 1), Subtype.ext (by simp [f1])⟩, rfl⟩)
              (Subgroup.zpowers_le.mpr ⟨⟨w1, Subgroup.mem_sup_right (Subgroup.mem_zpowers w1)⟩,
                ⟨(1, Multiplicative.ofAdd 1), Subtype.ext (by simp [f1])⟩, rfl⟩)
            exact hle hg
          rcases this with ⟨_, ⟨p, rfl⟩, hp⟩
          exact ⟨p, Subtype.ext hp⟩
        rw [← Nat.card_congr (Equiv.ofBijective f1 ⟨hf1_inj, hf1_surj⟩), Nat.card_prod, hHcard]
        rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
      have ⟨y2, hy2⟩ : ∃ g : P, g ∉ H1 := by
        by_contra h; push Not at h
        have : H1 = ⊤ := eq_top_iff.mpr fun g _ => h g
        have : Nat.card H1 = 16 := by rw [this, Nat.card_congr Subgroup.topEquiv.toEquiv, hP]
        omega
      obtain ⟨w2, hw2H1, hw22⟩ := exists_involution_outside (m := 2) x hord4 hexp4 H1
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers x)) y2 hy2 (hsqH y2)
      obtain ⟨eP⟩ := comm_split_inv H1 w2 hw2H1 hw22 (by omega)
      obtain ⟨eH1⟩ := comm_split_inv (H.subgroupOf H1) ⟨w1, Subgroup.mem_sup_right (Subgroup.mem_zpowers w1)⟩
        (fun h => hw1H h) (Subtype.ext hw12) (by
          have hcardSub : Nat.card (H.subgroupOf H1) = 4 := by
            rw [← hHcard]; exact Nat.card_congr
              { toFun := fun a => ⟨a.1.1, a.2⟩
                invFun := fun a => ⟨⟨a.1, Subgroup.mem_sup_left a.2⟩, a.2⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          omega)
      have hcardSub : Nat.card (H.subgroupOf H1) = 4 := by
        rw [← hHcard]; exact Nat.card_congr
          { toFun := fun a => ⟨a.1.1, a.2⟩
            invFun := fun a => ⟨⟨a.1, Subgroup.mem_sup_left a.2⟩, a.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      obtain ⟨eH⟩ := cyclic_card_mulEquiv_zmod (n := 4) hcardSub
        ⟨⟨x, Subgroup.mem_sup_left (Subgroup.mem_zpowers x)⟩, Subgroup.mem_zpowers x⟩
        (by rw [orderOf_sub_eq, orderOf_sub_eq]; exact hord4)
      exact ⟨(eP.trans ((eH1.trans (eH.prodCongr (MulEquiv.refl _))).prodCongr (MulEquiv.refl _))).trans
        MulEquiv.prodAssoc⟩
  · -- max order = 8: C_8 × C_2
    right; left
    let H := Subgroup.zpowers x
    have hHcard : Nat.card H = 8 := (Nat.card_zpowers x).trans (by simpa using hxk)
    have hidx : H.index = 2 := by have := Subgroup.card_mul_index H; rw [hHcard, hP] at this; omega
    have ⟨y, hy⟩ : ∃ y : P, y ∉ H := by
      by_contra h; push Not at h
      have : H = ⊤ := eq_top_iff.mpr fun g _ => h g
      have : Nat.card H = 16 := by rw [this, Nat.card_congr Subgroup.topEquiv.toEquiv, hP]
      omega
    have hy2 : y * y ∈ H := by
      have hq : (QuotientGroup.mk y : P ⧸ H) ^ 2 = 1 := by
        have hc : Nat.card (P ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hidx]
        exact hc ▸ pow_card_eq_one'
      rwa [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hq
    obtain ⟨w, hwH, hw2⟩ := exists_involution_outside (m := 4) x (by simpa using hxk)
      (by simpa [hxk] using hexp) H (Subgroup.mem_zpowers x) y hy hy2
    obtain ⟨e1⟩ := comm_split_inv H w hwH hw2 (by omega)
    obtain ⟨eH⟩ := cyclic_card_mulEquiv_zmod (n := 8) hHcard ⟨x, Subgroup.mem_zpowers x⟩
      (by rw [orderOf_sub_eq]; simpa using hxk)
    exact ⟨e1.trans (eH.prodCongr (MulEquiv.refl _))⟩
  · left; exact cyclic_card_mulEquiv_zmod (n := 16) hP x (by simpa using hxk)

-- Helper: no group of order 16 has |Z(P)| = 2 and P/Z(P) abelian!
private lemma not_quot_center_abelian_of_card16_center2 {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 16) (hZ : Nat.card (Subgroup.center P) = 2)
    (hQab : ∀ a b : P ⧸ Subgroup.center P, a * b = b * a) : False := by
  let Z := Subgroup.center P
  obtain ⟨eZ⟩ := prime_card_mulEquiv_zmod (p := 2) hZ
  have hQcard : Nat.card (P ⧸ Z) = 8 := by
    have hm := Subgroup.card_mul_index Z; rw [Subgroup.index_eq_card, hZ, hP] at hm; omega
  have hcomm_in_Z : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ Z := fun g h => by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z (g * h * g⁻¹ * h⁻¹) = 1
    simp only [map_mul, map_inv, hQab (QuotientGroup.mk' Z g) (QuotientGroup.mk' Z h)]; group
  let ω : P → P → ZMod 2 := fun g h => Multiplicative.toAdd (eZ ⟨g * h * g⁻¹ * h⁻¹, hcomm_in_Z g h⟩)
  have hZcent : ∀ z ∈ Z, ∀ u : P, z * u = u * z := fun z hz u => (Subgroup.mem_center_iff.mp hz u).symm
  have hω_right : ∀ g h₁ h₂ : P, ω g (h₁ * h₂) = ω g h₁ + ω g h₂ := fun g h₁ h₂ => by
    dsimp only [ω]
    have hmul : g * (h₁ * h₂) * g⁻¹ * (h₁ * h₂)⁻¹ =
        (g * h₁ * g⁻¹ * h₁⁻¹) * (g * h₂ * g⁻¹ * h₂⁻¹) := by
      have hc := hZcent _ (hcomm_in_Z g h₂) h₁
      calc g * (h₁ * h₂) * g⁻¹ * (h₁ * h₂)⁻¹
          = (g * h₁ * g⁻¹ * h₁⁻¹) * (h₁ * (g * h₂ * g⁻¹ * h₂⁻¹) * h₁⁻¹) := by group
        _ = (g * h₁ * g⁻¹ * h₁⁻¹) * (g * h₂ * g⁻¹ * h₂⁻¹) := by rw [← hc]; group
    have := congrArg (fun x : Z => Multiplicative.toAdd (eZ x)) (Subtype.ext hmul :
      (⟨_, hcomm_in_Z g (h₁ * h₂)⟩ : Z) = ⟨_, hcomm_in_Z g h₁⟩ * ⟨_, hcomm_in_Z g h₂⟩)
    rw [map_mul, toAdd_mul] at this; exact this
  have hω_self : ∀ g : P, ω g g = 0 := fun g => by
    dsimp only [ω]; have : g * g * g⁻¹ * g⁻¹ = 1 := by group
    simpa [this] using congrArg Multiplicative.toAdd (map_one eZ)
  have hω_symm : ∀ g h : P, ω g h = ω h g := fun g h => by
    have hz2 : ∀ u : ZMod 2, -u = u := fun u => by revert u; decide
    have hinv : (g * h * g⁻¹ * h⁻¹)⁻¹ = h * g * h⁻¹ * g⁻¹ := by group
    have := congrArg (fun x : Z => Multiplicative.toAdd (eZ x)) (Subtype.ext hinv :
      (⟨_, hcomm_in_Z g h⟩ : Z)⁻¹ = ⟨_, hcomm_in_Z h g⟩)
    rw [map_inv, toAdd_inv, hz2] at this; exact this
  have hω_left : ∀ g₁ g₂ h : P, ω (g₁ * g₂) h = ω g₁ h + ω g₂ h := fun g₁ g₂ h => by
    rw [hω_symm, hω_right, hω_symm h g₁, hω_symm h g₂]
  have hω_zero_iff : ∀ g : P, (∀ h : P, ω g h = 0) → g ∈ Z := fun g hg => by
    rw [Subgroup.mem_center_iff]; intro h
    have h1 : (⟨g * h * g⁻¹ * h⁻¹, hcomm_in_Z g h⟩ : Z) = 1 :=
      eZ.injective (Multiplicative.toAdd.injective (by rw [map_one, toAdd_one]; exact hg h))
    have h2 : g * h * g⁻¹ * h⁻¹ = 1 := congrArg Subtype.val h1
    calc h * g = (g * h * g⁻¹ * h⁻¹)⁻¹ * (g * h) := by group
      _ = g * h := by rw [h2, inv_one, one_mul]
  letI : CommGroup (P ⧸ Z) := { (inferInstance : Group (P ⧸ Z)) with mul_comm := hQab }
  rcases classify_8_abelian hQcard with h8 | h42 | h23
  · rcases h8 with ⟨e8⟩
    have hPab : ∀ a b : P, a * b = b * a := abelian_of_quot_center_cyclic
      ⟨e8.symm (Multiplicative.ofAdd 1), fun q =>
        ⟨((Multiplicative.toAdd (e8 q)).val : ℤ), by
          dsimp only; rw [← map_zpow]; apply e8.injective; rw [e8.apply_symm_apply]
          apply Multiplicative.toAdd.injective; simp [zpow_natCast]⟩⟩
    have htop : Z = ⊤ := eq_top_iff.mpr fun g _ => Subgroup.mem_center_iff.mpr fun h => hPab h g
    have : Nat.card Z = 16 := by rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hP]
    have hZ2 : Nat.card Z = 2 := hZ
    omega
  · rcases h42 with ⟨e42⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective Z (e42.symm (Multiplicative.ofAdd (1 : ZMod 4), 1))
    have hu2_in_Z : u * u ∈ Z := hω_zero_iff (u * u) fun h => by
      rw [hω_left]; exact zmod2_add_self (ω u h)
    have hq1 : QuotientGroup.mk' Z (u * u) = 1 := (QuotientGroup.eq_one_iff _).mpr hu2_in_Z
    rw [map_mul, hu, ← map_mul] at hq1
    have := congrArg (fun p : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) => Multiplicative.toAdd p.1)
      (e42.symm.injective (hq1.trans (map_one e42.symm).symm))
    revert this; decide
  · rcases h23 with ⟨e23⟩
    obtain ⟨u0, hu0⟩ := QuotientGroup.mk'_surjective Z (e23.symm fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
    obtain ⟨u1, hu1⟩ := QuotientGroup.mk'_surjective Z (e23.symm fun i => if i = 1 then Multiplicative.ofAdd 1 else 1)
    obtain ⟨u2, hu2⟩ := QuotientGroup.mk'_surjective Z (e23.symm fun i => if i = 2 then Multiplicative.ofAdd 1 else 1)
    have hgen : ∀ h : P, ∃ z ∈ Z, ∃ c0 c1 c2 : ZMod 2, h = z * u0 ^ c0.val * u1 ^ c1.val * u2 ^ c2.val := fun h => by
      let v := e23 (QuotientGroup.mk' Z h)
      refine ⟨h * (u0 ^ (Multiplicative.toAdd (v 0)).val * u1 ^ (Multiplicative.toAdd (v 1)).val *
        u2 ^ (Multiplicative.toAdd (v 2)).val)⁻¹, ?_,
        Multiplicative.toAdd (v 0), Multiplicative.toAdd (v 1), Multiplicative.toAdd (v 2), by group⟩
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' Z _ = 1
      simp only [map_mul, map_inv, map_pow, hu0, hu1, hu2]
      apply e23.injective
      simp only [map_mul, map_inv, map_pow, e23.apply_symm_apply, map_one]
      ext i; fin_cases i
      · change Multiplicative.toAdd (v 0 * (Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd (v 0)).val *
            1 ^ (Multiplicative.toAdd (v 1)).val * 1 ^ (Multiplicative.toAdd (v 2)).val)⁻¹) = 0
        rcases zmod2_eq (Multiplicative.toAdd (v 0)) with h' | h' <;> simp [h', zmod2_add_self]
      · change Multiplicative.toAdd (v 1 * (1 ^ (Multiplicative.toAdd (v 0)).val *
            Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd (v 1)).val * 1 ^ (Multiplicative.toAdd (v 2)).val)⁻¹) = 0
        rcases zmod2_eq (Multiplicative.toAdd (v 1)) with h' | h' <;> simp [h', zmod2_add_self]
      · change Multiplicative.toAdd (v 2 * (1 ^ (Multiplicative.toAdd (v 0)).val *
            1 ^ (Multiplicative.toAdd (v 1)).val * Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd (v 2)).val)⁻¹) = 0
        rcases zmod2_eq (Multiplicative.toAdd (v 2)) with h' | h' <;> simp [h', zmod2_add_self]
    have hω_pow_l : ∀ g h : P, ∀ c : ZMod 2, ω (g ^ c.val) h = c * ω g h := fun g h c => by
      rcases zmod2_eq c with rfl | rfl
      · simp only [zmod2_val_zero, pow_zero, zero_mul]
        dsimp only [ω]; simp
      · simp
    have hω_Z_l : ∀ z ∈ Z, ∀ h : P, ω z h = 0 := fun z hz h => by
      dsimp only [ω]
      have : z * h * z⁻¹ * h⁻¹ = 1 := by rw [hZcent z hz h]; group
      simpa [this] using congrArg Multiplicative.toAdd (map_one eZ)
    let a := ω u1 u2; let b := ω u0 u2; let c := ω u0 u1
    by_cases hall0 : a = 0 ∧ b = 0 ∧ c = 0
    · have hu0Z : u0 ∈ Z := hω_zero_iff u0 fun h => by
        obtain ⟨z, hz, c0, c1, c2, rfl⟩ := hgen h
        rw [hω_symm, hω_left, hω_left, hω_left, hω_Z_l z hz, hω_pow_l, hω_pow_l, hω_pow_l,
          hω_self, hω_symm u1 u0, hω_symm u2 u0]
        simp [hall0.2.1, hall0.2.2, b, c]
      have hq := (QuotientGroup.eq_one_iff u0).mpr hu0Z
      change QuotientGroup.mk' Z u0 = 1 at hq; rw [hu0] at hq
      have := congrArg Multiplicative.toAdd (congrFun (e23.symm.injective (hq.trans (map_one e23.symm).symm)) 0)
      revert this; decide
    · let w := u0 ^ a.val * u1 ^ b.val * u2 ^ c.val
      have hwZ : w ∈ Z := hω_zero_iff w fun h => by
        have hw_ui : ω w u0 = 0 ∧ ω w u1 = 0 ∧ ω w u2 = 0 := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [w]
            rw [hω_left, hω_left, hω_pow_l, hω_pow_l, hω_pow_l, hω_self, hω_symm u1 u0, hω_symm u2 u0]
            show a * 0 + b * c + c * b = 0; rw [mul_zero, zero_add, mul_comm c b, zmod2_add_self]
          · dsimp only [w]
            rw [hω_left, hω_left, hω_pow_l, hω_pow_l, hω_pow_l, hω_self, hω_symm u2 u1]
            show a * c + b * 0 + c * a = 0; rw [mul_zero, add_zero, mul_comm c a, zmod2_add_self]
          · dsimp only [w]
            rw [hω_left, hω_left, hω_pow_l, hω_pow_l, hω_pow_l, hω_self]
            show a * b + b * a + c * 0 = 0; rw [mul_zero, add_zero, mul_comm b a, zmod2_add_self]
        obtain ⟨z, hz, c0, c1, c2, rfl⟩ := hgen h
        rw [hω_symm, hω_left, hω_left, hω_left, hω_Z_l z hz, hω_pow_l, hω_pow_l, hω_pow_l,
          hω_symm u0 w, hω_symm u1 w, hω_symm u2 w, hw_ui.1, hw_ui.2.1, hw_ui.2.2]
        simp
      have hq : QuotientGroup.mk' Z w = 1 := (QuotientGroup.eq_one_iff w).mpr hwZ
      dsimp only [w] at hq
      simp only [map_mul, map_pow, hu0, hu1, hu2] at hq
      rw [← map_pow e23.symm, ← map_pow e23.symm, ← map_pow e23.symm,
          ← map_mul e23.symm, ← map_mul e23.symm] at hq
      have he := e23.symm.injective (hq.trans (map_one e23.symm).symm)
      have ha0 : a = 0 := by
        have h0 := congrArg Multiplicative.toAdd (congrFun he 0)
        rcases zmod2_eq a with h | h
        · exact h
        · simp [h] at h0
      have hb0 : b = 0 := by
        have h1 := congrArg Multiplicative.toAdd (congrFun he 1)
        rcases zmod2_eq b with h | h
        · exact h
        · simp [h] at h1
      have hc0 : c = 0 := by
        have h2 := congrArg Multiplicative.toAdd (congrFun he 2)
        rcases zmod2_eq c with h | h
        · exact h
        · simp [h] at h2
      exact hall0 ⟨ha0, hb0, hc0⟩

-- Non-abelian order 16 with |Z(P)| = 2: D16 (7,0), Q16 (7,4), SD16 (3,0)
private lemma classify_16_center2 {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 16) (hZ : Nat.card (Subgroup.center P) = 2) :
    Nonempty (HasCyc8Ext P 7 0) ∨ Nonempty (HasCyc8Ext P 7 4) ∨ Nonempty (HasCyc8Ext P 3 0) := by
  let Z := Subgroup.center P
  have hQcard : Nat.card (P ⧸ Z) = 8 := by
    have hm := Subgroup.card_mul_index Z; rw [Subgroup.index_eq_card, hZ, hP] at hm; omega
  have hQnonab : ¬ ∀ a b : P ⧸ Z, a * b = b * a :=
    not_quot_center_abelian_of_card16_center2 hP hZ
  have hZcent : ∀ z ∈ Z, ∀ g : P, z * g = g * z := fun z hz g => (Subgroup.mem_center_iff.mp hz g).symm
  have hZmem2 : ∀ z ∈ Z, z * z = 1 := fun z hz => by
    have h := pow_card_eq_one' (x := (⟨z, hz⟩ : Z)); rw [hZ, sq] at h; exact congrArg Subtype.val h
  rcases classify_8_nonab hQcard hQnonab with hED | hEQ
  · -- P/Z ≅ D8: r = ED.x * ED.y (order 4 in D8), s = ED.x (order 2 in D8), s r s⁻¹ = r⁻¹!
    rcases hED with ⟨ED⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z (ED.x * ED.y)
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Z ED.x
    have hr2_ne1 : (ED.x * ED.y) * (ED.x * ED.y) ≠ 1 := by
      have h1 : (ED.x * ED.y) * (ED.x * ED.y) = ED.toZ (Multiplicative.ofAdd (1 : ZMod 2)) := by
        calc ED.x * ED.y * (ED.x * ED.y) = ED.x * (ED.y * ED.x) * ED.y := by group
          _ = ED.x * (ED.toZ (Multiplicative.ofAdd 1) * ED.x * ED.y) * ED.y := by rw [ED.hyx]
          _ = ED.toZ (Multiplicative.ofAdd 1) * (ED.x * ED.x) * (ED.y * ED.y) := by
              rw [← mul_assoc ED.x, ← mul_assoc ED.x, ← ED.toZ_cent _ ED.x]; group
          _ = ED.toZ (Multiplicative.ofAdd 1) := by rw [ED.hx2, ED.hy2]; simp
      rw [h1]; intro h0
      have := Multiplicative.ofAdd.injective (ED.toZ_inj (h0.trans (map_one ED.toZ).symm))
      revert this; decide
    have hr4_eq1 : (ED.x * ED.y) ^ 4 = 1 := by
      have h1 : (ED.x * ED.y) * (ED.x * ED.y) = ED.toZ (Multiplicative.ofAdd (1 : ZMod 2)) := by
        calc ED.x * ED.y * (ED.x * ED.y) = ED.x * (ED.y * ED.x) * ED.y := by group
          _ = ED.x * (ED.toZ (Multiplicative.ofAdd 1) * ED.x * ED.y) * ED.y := by rw [ED.hyx]
          _ = ED.toZ (Multiplicative.ofAdd 1) * (ED.x * ED.x) * (ED.y * ED.y) := by
              rw [← mul_assoc ED.x, ← mul_assoc ED.x, ← ED.toZ_cent _ ED.x]; group
          _ = ED.toZ (Multiplicative.ofAdd 1) := by rw [ED.hx2, ED.hy2]; simp
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, h1, ← map_mul]
      convert map_one ED.toZ; apply Multiplicative.toAdd.injective; decide
    have hsrs : ED.x * (ED.x * ED.y) * ED.x⁻¹ = (ED.x * ED.y)⁻¹ := by
      have hx_inv : ED.x⁻¹ = ED.x := inv_eq_of_mul_eq_one_right (by simpa using ED.hx2)
      have hxy_inv : (ED.x * ED.y) * (ED.y * ED.x) = 1 := by
        calc ED.x * ED.y * (ED.y * ED.x) = ED.x * (ED.y * ED.y) * ED.x := by group
          _ = ED.x * ED.x := by rw [ED.hy2]; simp
          _ = 1 := by simpa using ED.hx2
      calc ED.x * (ED.x * ED.y) * ED.x⁻¹ = (ED.x * ED.x) * ED.y * ED.x := by rw [hx_inv]; group
        _ = ED.y * ED.x := by rw [ED.hx2]; simp
        _ = (ED.x * ED.y)⁻¹ := eq_inv_of_mul_eq_one_right hxy_inv
    have hgen_D8 : ∀ q : P ⧸ Z, q ∈ Subgroup.closure ({ED.x * ED.y, ED.x} : Set (P ⧸ Z)) := fun q => by
      have hx_in : ED.x ∈ Subgroup.closure ({ED.x * ED.y, ED.x} : Set (P ⧸ Z)) :=
        Subgroup.subset_closure (by simp)
      have hxy_in : ED.x * ED.y ∈ Subgroup.closure ({ED.x * ED.y, ED.x} : Set (P ⧸ Z)) :=
        Subgroup.subset_closure (by simp)
      have hy_in : ED.y ∈ Subgroup.closure ({ED.x * ED.y, ED.x} : Set (P ⧸ Z)) := by
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hx_in) hxy_in; simpa using this
      have hz_in : ED.toZ (Multiplicative.ofAdd (1 : ZMod 2)) ∈ Subgroup.closure ({ED.x * ED.y, ED.x} : Set (P ⧸ Z)) := by
        have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hy_in hx_in) (Subgroup.inv_mem _ hxy_in)
        have hsimp : ED.toZ (Multiplicative.ofAdd (1 : ZMod 2)) * ED.x * ED.y * (ED.x * ED.y)⁻¹ =
          ED.toZ (Multiplicative.ofAdd (1 : ZMod 2)) := by
          rw [mul_assoc (ED.toZ (Multiplicative.ofAdd (1 : ZMod 2))) ED.x ED.y, mul_inv_cancel_right]
        rw [ED.hyx, hsimp] at this; exact this
      obtain ⟨⟨a, i, j⟩, rfl⟩ := (centralV4_eval_bij
        (by rw [hQcard]; simp [Nat.card_eq_fintype_card, ZMod.card]) ED).surjective q
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.pow_mem _ hx_in _)) (Subgroup.pow_mem _ hy_in _)
      rcases zmod2_eq a with rfl | rfl
      · simp
      · exact hz_in
    have hgen_P : ∀ g : P, g ∈ Subgroup.closure (({x, y} : Set P) ∪ (Z : Set P)) := fun g => by
      let C := Subgroup.closure (({x, y} : Set P) ∪ (Z : Set P))
      have hq : QuotientGroup.mk' Z g ∈ C.map (QuotientGroup.mk' Z) := by
        have h1 := hgen_D8 (QuotientGroup.mk' Z g)
        have hle : Subgroup.closure ({ED.x * ED.y, ED.x} : Set (P ⧸ Z)) ≤ C.map (QuotientGroup.mk' Z) := by
          rw [Subgroup.closure_le]
          rintro q (rfl | rfl)
          · exact ⟨x, Subgroup.subset_closure (Or.inl (by simp)), hx⟩
          · exact ⟨y, Subgroup.subset_closure (Or.inl (by simp)), hy⟩
        exact hle h1
      rcases hq with ⟨c, hc, hcg⟩
      have hdiff : c⁻¹ * g ∈ Z := QuotientGroup.eq.mp hcg
      have : g = c * (c⁻¹ * g) := by group
      rw [this]; exact C.mul_mem hc (Subgroup.subset_closure (Or.inr hdiff))
    -- y x y⁻¹ = x⁻¹ * z0 for some z0 ∈ Z, so y x² y⁻¹ = x⁻²
    have hyxy_diff : x * (y * x * y⁻¹) ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' Z _ = 1
      simp only [map_mul, map_inv, hx, hy, hsrs, mul_inv_cancel]
    have hyx2y : y * (x * x) * y⁻¹ = (x * x)⁻¹ := by
      let z0 := x * (y * x * y⁻¹)
      have hyxy : y * x * y⁻¹ = x⁻¹ * z0 := by dsimp only [z0]; group
      calc y * (x * x) * y⁻¹ = (y * x * y⁻¹) * (y * x * y⁻¹) := by group
        _ = (x⁻¹ * z0) * (x⁻¹ * z0) := by rw [hyxy]
        _ = x⁻¹ * (z0 * x⁻¹) * z0 := by group
        _ = (x⁻¹ * x⁻¹) * (z0 * z0) := by rw [hZcent z0 hyxy_diff x⁻¹]; group
        _ = (x * x)⁻¹ := by rw [hZmem2 z0 hyxy_diff, mul_one, mul_inv_rev]
    have hx2_notZ : x * x ∉ Z := fun h => by
      have hq : QuotientGroup.mk' Z (x * x) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      rw [map_mul, hx] at hq; exact hr2_ne1 hq
    have hx4_inZ : x ^ 4 ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' Z (x ^ 4) = 1
      rw [map_pow, hx, hr4_eq1]
    have hx4_ne1 : x ^ 4 ≠ 1 := fun h4 => hx2_notZ (by
      have hx2_inv : (x * x)⁻¹ = x * x := by
        apply inv_eq_of_mul_eq_one_right
        rwa [show (x * x) * (x * x) = x ^ 4 by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]]
      have hcomm_y : y * (x * x) = (x * x) * y := by
        calc y * (x * x) = (y * (x * x) * y⁻¹) * y := by group
          _ = (x * x) * y := by rw [hyx2y, hx2_inv]
      rw [Subgroup.mem_center_iff]; intro g
      refine Subgroup.closure_induction (p := fun u _ => u * (x * x) = (x * x) * u) ?_ (by simp)
        (fun a b _ _ ha hb => by calc a * b * (x * x) = a * (x * x) * b := by rw [mul_assoc, hb, ← mul_assoc]
          _ = x * x * (a * b) := by rw [ha, mul_assoc])
        (fun a _ ha => by calc a⁻¹ * (x * x) = a⁻¹ * (x * x * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * (x * x)) * a⁻¹ := by rw [ha]
          _ = x * x * a⁻¹ := by group)
        (hgen_P g)
      rintro u ((rfl | rfl) | huZ)
      · group
      · exact hcomm_y
      · exact hZcent u huZ _)
    have hx_ord : orderOf x = 8 := by
      have hx8 : x ^ 8 = 1 := by
        rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; exact hZmem2 _ hx4_inZ
      have hd : orderOf x ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one hx8
      obtain ⟨m, hm3, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      interval_cases m
      · exfalso; exact hx4_ne1 (by rw [orderOf_eq_one_iff.mp hm]; simp)
      · exfalso; exact hx4_ne1 (by
          rw [pow_one] at hm; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← hm, pow_orderOf_eq_one, one_pow])
      · exfalso; exact hx4_ne1 (by have h := pow_orderOf_eq_one x; rw [hm] at h; simpa using h)
      · simpa using hm
    have hZ_eq : ∀ z ∈ Z, z = 1 ∨ z = x ^ 4 := fun z hz => by
      classical
      haveI : Fintype Z := Fintype.ofFinite Z
      by_contra h; push Not at h
      have h3 : ({1, ⟨x ^ 4, hx4_inZ⟩, ⟨z, hz⟩} : Finset Z).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hx4_ne1.symm, h.1.symm]),
            Finset.card_pair (by simp [Subtype.ext_iff, h.2.symm])]
      have hle := Finset.card_le_univ ({1, ⟨x ^ 4, hx4_inZ⟩, ⟨z, hz⟩} : Finset Z)
      rw [← Nat.card_eq_fintype_card, hZ] at hle; omega
    have hy_not : y ∉ Subgroup.zpowers x := fun hyx => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyx
      have hcomm : y * (x * x) = (x * x) * y := by
        rw [← hk, show x * x = x ^ (2 : ℤ) by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq], ← zpow_add, add_comm, zpow_add]
      have : (x * x)⁻¹ = x * x := by rw [← hyx2y, hcomm]; group
      exact hx4_ne1 (by
        have h1 : (x * x) * (x * x) = 1 := by nth_rw 1 [← this]; exact inv_mul_cancel _
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]; exact h1)
    have hy2_inZ' : y * y ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' Z (y * y) = 1
      rw [map_mul, hy, ED.hx2]; simp
    have hx8 : x ^ 8 = 1 := hx_ord ▸ pow_orderOf_eq_one x
    have hx_inv7 : x⁻¹ = x ^ 7 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hx8])
    have hyx_cases : y * x = x ^ 7 * y ∨ y * x = x ^ 3 * y := by
      rcases hZ_eq _ hyxy_diff with h1 | h4
      · left; calc y * x = (y * x * y⁻¹) * y := by group
          _ = x⁻¹ * y := by rw [eq_inv_mul_of_mul_eq h1]; group
          _ = x ^ 7 * y := by rw [hx_inv7]
      · right; calc y * x = (y * x * y⁻¹) * y := by group
          _ = (x⁻¹ * x ^ 4) * y := by rw [eq_inv_mul_of_mul_eq h4]
          _ = x ^ 3 * y := by rw [show x ^ 4 = x * x ^ 3 by rw [pow_succ']]; group
    rcases hyx_cases with h7 | h3 <;> rcases hZ_eq _ hy2_inZ' with hr0 | hr4
    · exact Or.inl ⟨⟨x, y, hx_ord, hy_not, by simpa using hr0, h7⟩⟩
    · exact Or.inr (Or.inl ⟨⟨x, y, hx_ord, hy_not, hr4, h7⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨x, y, hx_ord, hy_not, by simpa using hr0, h3⟩⟩)
    · -- (k=3, r=4): replace y with x * y! (xy)^2 = x(x^3 y)y = x^4 * x^4 = 1!
      right; right; refine ⟨⟨x, x * y, hx_ord, ?_, ?_, ?_⟩⟩
      · intro hxy; apply hy_not
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers x)) hxy
        simpa using this
      · calc x * y * (x * y) = x * (y * x) * y := by group
          _ = x * (x ^ 3 * y) * y := by rw [h3]
          _ = x ^ 4 * (y * y) := by rw [show x ^ 4 = x * x ^ 3 by rw [pow_succ']]; group
          _ = x ^ 8 := by rw [hr4, ← pow_add]
          _ = x ^ 0 := by rw [hx8, pow_zero]
      · calc x * y * x = x * (y * x) := by group
          _ = x * (x ^ 3 * y) := by rw [h3]
          _ = x ^ 3 * (x * y) := by rw [← mul_assoc, ← pow_succ', ← mul_assoc, ← pow_succ]
  · -- P/Z ≅ Q8: IMPOSSIBLE! x² = y² * z^ε commutes with both x and y, hence x² ∈ Z!
    rcases hEQ with ⟨EQ⟩
    exfalso
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z EQ.x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Z EQ.y
    have hx2_eq_y2 : (y * y)⁻¹ * (x * x) ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' Z _ = 1
      simp only [map_mul, map_inv, hx, hy, EQ.hx2, EQ.hy2, inv_mul_cancel]
    have hx2_notZ : x * x ∉ Z := fun h => by
      have hq : QuotientGroup.mk' Z (x * x) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      rw [map_mul, hx, EQ.hx2] at hq
      have := Multiplicative.ofAdd.injective (EQ.toZ_inj (hq.trans (map_one EQ.toZ).symm))
      revert this; decide
    have hcomm_y : y * (x * x) = (x * x) * y := by
      let z0 := (y * y)⁻¹ * (x * x)
      have hx2 : x * x = y * y * z0 := by dsimp only [z0]; group
      rw [hx2]
      calc y * (y * y * z0) = (y * y) * (y * z0) := by group
        _ = (y * y) * (z0 * y) := by rw [hZcent z0 hx2_eq_y2 y]
        _ = y * y * z0 * y := by group
    -- x, y generate Q8 (since x^2 = z, so ⟨x, y⟩ contains z, x, y → order 8)
    have hgen_Q8 : Subgroup.closure ({EQ.x, EQ.y} : Set (P ⧸ Z)) = ⊤ := eq_top_iff.mpr fun q _ => by
      have hx_in : EQ.x ∈ Subgroup.closure ({EQ.x, EQ.y} : Set (P ⧸ Z)) := Subgroup.subset_closure (by simp)
      have hy_in : EQ.y ∈ Subgroup.closure ({EQ.x, EQ.y} : Set (P ⧸ Z)) := Subgroup.subset_closure (by simp)
      have hz_in : EQ.toZ (Multiplicative.ofAdd (1 : ZMod 2)) ∈ Subgroup.closure ({EQ.x, EQ.y} : Set (P ⧸ Z)) := by
        rw [← EQ.hx2]; exact Subgroup.mul_mem _ hx_in hx_in
      obtain ⟨⟨a, i, j⟩, rfl⟩ := (centralV4_eval_bij
        (by rw [hQcard]; simp [Nat.card_eq_fintype_card, ZMod.card]) EQ).surjective q
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.pow_mem _ hx_in _)) (Subgroup.pow_mem _ hy_in _)
      rcases zmod2_eq a with rfl | rfl
      · simp
      · exact hz_in
    apply hx2_notZ; rw [Subgroup.mem_center_iff]; intro g
    let C := Subgroup.closure (({x, y} : Set P) ∪ (Z : Set P))
    have hgC : g ∈ C := by
      have hle : Subgroup.closure ({EQ.x, EQ.y} : Set (P ⧸ Z)) ≤ C.map (QuotientGroup.mk' Z) := by
        rw [Subgroup.closure_le]; rintro q (rfl | rfl)
        · exact ⟨x, Subgroup.subset_closure (Or.inl (by simp)), hx⟩
        · exact ⟨y, Subgroup.subset_closure (Or.inl (by simp)), hy⟩
      have hmem : QuotientGroup.mk' Z g ∈ C.map (QuotientGroup.mk' Z) := hle (hgen_Q8 ▸ Subgroup.mem_top _)
      rcases hmem with ⟨c, hc, hcg⟩
      have : g = c * (c⁻¹ * g) := by group
      rw [this]; exact C.mul_mem hc (Subgroup.subset_closure (Or.inr (QuotientGroup.eq.mp hcg)))
    refine Subgroup.closure_induction (p := fun u _ => u * (x * x) = (x * x) * u) ?_ (by simp)
      (fun a b _ _ ha hb => by calc a * b * (x * x) = a * (x * x) * b := by rw [mul_assoc, hb, ← mul_assoc]
        _ = x * x * (a * b) := by rw [ha, mul_assoc])
      (fun a _ ha => by calc a⁻¹ * (x * x) = a⁻¹ * (x * x * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * (x * x)) * a⁻¹ := by rw [ha]
        _ = x * x * a⁻¹ := by group)
      hgC
    rintro u ((rfl | rfl) | huZ)
    · group
    · exact hcomm_y
    · exact hZcent u huZ _

-- Non-abelian order 16 with |Z(P)| = 4: 2 over C4 + 4 over C2 × C2
private lemma classify_16_center4 {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 16) (hZ : Nat.card (Subgroup.center P) = 4)
    (hnonab : ¬ ∀ a b : P, a * b = b * a) :
    Nonempty (HasCentralV4 P (ZMod 4) 0 0 2) ∨
    Nonempty (HasCentralV4 P (ZMod 4) 0 1 2) ∨
    Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (0, 0) (0, 0) (1, 0)) ∨
    Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (1, 0) (1, 0) (1, 0)) ∨
    Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (0, 0) (0, 1) (1, 0)) ∨
    Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (1, 0) (0, 1) (1, 0)) := by
  rcases classify_4 hZ with hC4 | hV4
  · rcases hC4 with ⟨eC4⟩
    obtain ⟨α, β, γ, hγne, hγ2, ⟨E⟩⟩ := hasCentralV4_of_quot4 eC4.symm
      (by rw [hP]; simp [Nat.card_eq_fintype_card, ZMod.card]) hnonab
    have hγeq : γ = 2 := by clear E; revert γ hγne hγ2; decide
    subst hγeq
    -- Shift α and β mod 2 using shiftX / swap
    have h2 : (2 : ZMod 4) + 2 = 0 := by decide
    have shift_y : ∀ {a b : ZMod 4} (F : HasCentralV4 P (ZMod 4) a b 2) (z : ZMod 4),
        HasCentralV4 P (ZMod 4) a (b + z + z) 2 :=
      fun F z => centralV4_swap h2 (centralV4_shiftX (centralV4_swap h2 F) z)
    have reduce01 : ∀ {a b : ZMod 4}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        HasCentralV4 P (ZMod 4) a b 2 →
        Nonempty (HasCentralV4 P (ZMod 4) 0 0 2) ∨ Nonempty (HasCentralV4 P (ZMod 4) 0 1 2) := by
      rintro a b (rfl | rfl) (rfl | rfl) F
      · exact Or.inl ⟨F⟩
      · exact Or.inr ⟨F⟩
      · exact Or.inr ⟨centralV4_swap h2 F⟩
      · right; refine ⟨?_⟩
        have F1 := centralV4_shearX F
        simpa [show (1 : ZMod 4) + 1 + 2 = 0 by decide] using F1
    have hredA : ∃ a' : ZMod 4, (a' = 0 ∨ a' = 1) ∧ Nonempty (HasCentralV4 P (ZMod 4) a' β 2) := by
      rcases zmod4_eq α with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, ⟨E⟩⟩
      · exact ⟨1, Or.inr rfl, ⟨E⟩⟩
      · exact ⟨0, Or.inl rfl, ⟨by simpa [show (2 : ZMod 4) + 1 + 1 = 0 by decide] using centralV4_shiftX E 1⟩⟩
      · exact ⟨1, Or.inr rfl, ⟨by simpa [show (3 : ZMod 4) + 1 + 1 = 1 by decide] using centralV4_shiftX E 1⟩⟩
    obtain ⟨a', ha', ⟨E1⟩⟩ := hredA
    have hredB : ∃ b' : ZMod 4, (b' = 0 ∨ b' = 1) ∧ Nonempty (HasCentralV4 P (ZMod 4) a' b' 2) := by
      rcases zmod4_eq β with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, ⟨E1⟩⟩
      · exact ⟨1, Or.inr rfl, ⟨E1⟩⟩
      · exact ⟨0, Or.inl rfl, ⟨by simpa [show (2 : ZMod 4) + 1 + 1 = 0 by decide] using shift_y E1 1⟩⟩
      · exact ⟨1, Or.inr rfl, ⟨by simpa [show (3 : ZMod 4) + 1 + 1 = 1 by decide] using shift_y E1 1⟩⟩
    obtain ⟨b', hb', ⟨E2⟩⟩ := hredB
    rcases reduce01 ha' hb' E2 with h00 | h01
    · exact Or.inl h00
    · exact Or.inr (Or.inl h01)
  · rcases hV4 with ⟨eV4⟩
    right; right
    let ePair : Multiplicative (ZMod 2 × ZMod 2) ≃* (Fin 2 → Multiplicative (ZMod 2)) :=
      { toFun := fun p => ![Multiplicative.ofAdd (Multiplicative.toAdd p).1,
                            Multiplicative.ofAdd (Multiplicative.toAdd p).2]
        invFun := fun f => Multiplicative.ofAdd (Multiplicative.toAdd (f 0), Multiplicative.toAdd (f 1))
        left_inv := fun p => by apply Multiplicative.toAdd.injective; simp
        right_inv := fun f => by ext i; fin_cases i <;> simp
        map_mul' := fun p q => by ext i; fin_cases i <;> rfl }
    obtain ⟨α, β, γ, hγne, _, ⟨E0⟩⟩ := hasCentralV4_of_quot4 (ePair.trans eV4.symm)
      (by rw [hP]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]) hnonab
    -- Map γ to (1, 0) via an AddAut of ZMod 2 × ZMod 2
    let swap2 : AddAut (ZMod 2 × ZMod 2) :=
      { toFun := fun p => (p.2, p.1), invFun := fun p => (p.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    let shear2 : AddAut (ZMod 2 × ZMod 2) :=
      { toFun := fun p => (p.1 + p.2, p.2), invFun := fun p => (p.1 + p.2, p.2),
        left_inv := fun ⟨a, b⟩ => Prod.ext (by change (a + b) + b = a; rw [add_assoc, zmod2_add_self, add_zero]) rfl,
        right_inv := fun ⟨a, b⟩ => Prod.ext (by change (a + b) + b = a; rw [add_assoc, zmod2_add_self, add_zero]) rfl,
        map_add' := fun p q => Prod.ext (by change (p.1 + q.1) + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2); ring) rfl }
    let shear2' : AddAut (ZMod 2 × ZMod 2) :=
      { toFun := fun p => (p.1, p.1 + p.2), invFun := fun p => (p.1, p.1 + p.2),
        left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by change a + (a + b) = b; rw [← add_assoc, zmod2_add_self, zero_add]),
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by change a + (a + b) = b; rw [← add_assoc, zmod2_add_self, zero_add]),
        map_add' := fun p q => Prod.ext rfl (by change (p.1 + q.1) + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2); ring) }
    have ccast : ∀ {α α' β β' γ γ' : ZMod 2 × ZMod 2},
        α = α' → β = β' → γ = γ' →
        HasCentralV4 P (ZMod 2 × ZMod 2) α β γ → HasCentralV4 P (ZMod 2 × ZMod 2) α' β' γ' :=
      fun hα hβ hγ F => hα ▸ hβ ▸ hγ ▸ F
    have hnormγ : ∃ a b : ZMod 2 × ZMod 2, Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) a b (1, 0)) := by
      rcases γ with ⟨g1, g2⟩
      rcases zmod2_eq g1 with rfl | rfl <;> rcases zmod2_eq g2 with rfl | rfl
      · exact absurd rfl hγne
      · exact ⟨_, _, ⟨centralV4_mapA E0 swap2⟩⟩
      · exact ⟨_, _, ⟨E0⟩⟩
      · exact ⟨_, _, ⟨ccast rfl rfl (by decide) (centralV4_mapA E0 shear2')⟩⟩
    obtain ⟨a, b, ⟨E⟩⟩ := hnormγ
    have h2 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) := by decide
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    rcases zmod2_eq a1 with rfl | rfl <;> rcases zmod2_eq a2 with rfl | rfl <;> rcases zmod2_eq b1 with rfl | rfl <;> rcases zmod2_eq b2 with rfl | rfl
    · exact Or.inl ⟨E⟩
    · exact Or.inr (Or.inr (Or.inl ⟨E⟩))
    · exact Or.inl ⟨ccast (by decide) rfl rfl (centralV4_shearX (centralV4_swap h2 E))⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ccast (by decide) (by decide) (by decide) (centralV4_mapA E shear2)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨centralV4_swap h2 E⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ccast (by decide) rfl rfl (centralV4_shearX E)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨centralV4_swap h2 E⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ccast (by decide) (by decide) (by decide) (centralV4_shearX (centralV4_mapA E shear2))⟩))
    · exact Or.inl ⟨ccast (by decide) rfl rfl (centralV4_shearX E)⟩
    · exact Or.inr (Or.inr (Or.inr ⟨E⟩))
    · exact Or.inr (Or.inl ⟨E⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨ccast (by decide) (by decide) (by decide) (centralV4_mapA E shear2)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ccast (by decide) (by decide) (by decide) (centralV4_mapA (centralV4_swap h2 E) shear2)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ccast (by decide) rfl rfl (centralV4_shearX E)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ccast (by decide) (by decide) (by decide) (centralV4_mapA (centralV4_swap h2 E) shear2)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ccast (by decide) (by decide) (by decide) (centralV4_shearX (centralV4_mapA E shear2))⟩))

/-! ### Putting the three upper bounds together: g 12 ≤ 5, g 24 ≤ 22, g 48 ≤ 87 -/

-- Helper: generators of HasCentralV4 (always generated by Z + {x, y})
private lemma centralV4_closure_eq_top {G A : Type*} [Group G] [Finite G] [AddCommGroup A] [Finite A]
    {α β γ : A} (hG : Nat.card G = 4 * Nat.card A) (E : HasCentralV4 G A α β γ)
    {k : ℕ} (s : Fin k → G)
    (hx : E.x ∈ Subgroup.closure (Set.range s))
    (hy : E.y ∈ Subgroup.closure (Set.range s))
    (hZ : ∀ a : A, E.toZ (Multiplicative.ofAdd a) ∈ Subgroup.closure (Set.range s)) :
    Subgroup.closure (Set.range s) = ⊤ :=
  eq_top_iff.mpr fun g _ => by
    obtain ⟨⟨a, i, j⟩, rfl⟩ := (centralV4_eval_bij hG E).surjective g
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hZ a) (Subgroup.pow_mem _ hx _))
      (Subgroup.pow_mem _ hy _)

private lemma cyc8Ext_closure_eq_top {G : Type*} [Group G] [Finite G] {k r : ℕ}
    (hG : Nat.card G = 16) (E : HasCyc8Ext G k r) :
    Subgroup.closure (Set.range ![E.x, E.y]) = ⊤ := by
  apply sg_eq_top_of_card; rw [hG]
  have hx : E.x ∈ Subgroup.closure (Set.range ![E.x, E.y]) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have hy : E.y ∈ Subgroup.closure (Set.range ![E.x, E.y]) :=
    Subgroup.subset_closure ⟨1, rfl⟩
  have hlt : Subgroup.zpowers E.x < Subgroup.closure (Set.range ![E.x, E.y]) :=
    lt_of_le_of_ne (Subgroup.zpowers_le.mpr hx) (fun h => E.hy_not (h ▸ hy))
  have hc := sg_card_lt_of_lt hlt
  rw [Nat.card_zpowers, E.hx_ord] at hc
  have hd : Nat.card (Subgroup.closure (Set.range ![E.x, E.y])) ∣ 2 ^ 4 := by
    have := Subgroup.card_subgroup_dvd_card (Subgroup.closure (Set.range ![E.x, E.y])); rwa [hG] at this
  obtain ⟨m, hm4, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  interval_cases m <;> omega

-- Bound on n_3 = 1 classes when Sylow-2 lies in a single iso-class with ≤ k generators
private lemma ncard_n3_one_of_gens {a k : ℕ} (P0 : Type) [Group P0] [Finite P0]
    (s : Fin k → P0) (hs : Subgroup.closure (Set.range s) = ⊤)
    (S : Set FiniteGrp.{0})
    (hS : ∀ G ∈ S, ∃ (P : Subgroup G), Nonempty (P ≃* P0) ∧
      ∃ φ : P →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] P)) :
    (Quotient.mk grpSetoid '' S).Finite ∧ (Quotient.mk grpSetoid '' S).ncard ≤ 2 ^ k := by
  classical
  have hcardHom := card_hom_mulAut3_le_of_gens s hs
  haveI : Finite (MulAut (Multiplicative (ZMod 3))) :=
    Finite.of_injective (fun f : MulAut _ => (f : _ → _)) DFunLike.coe_injective
  haveI : Finite (P0 →* MulAut (Multiplicative (ZMod 3))) :=
    Finite.of_injective (fun f : P0 →* _ => (f : P0 → _)) DFunLike.coe_injective
  haveI : Fintype (P0 →* MulAut (Multiplicative (ZMod 3))) := Fintype.ofFinite _
  let mkG : (P0 →* MulAut (Multiplicative (ZMod 3))) → Quotient grpSetoid :=
    fun φ => letI := finite_semidirect φ; Quotient.mk grpSetoid (FiniteGrp.of (Multiplicative (ZMod 3) ⋊[φ] P0))
  have h := ncard_image_le_of_surj_fin (Quotient.mk grpSetoid) S mkG (fun G hG => by
    rcases hS G hG with ⟨P, ⟨eP⟩, φ, ⟨eG⟩⟩
    obtain ⟨φ', eT⟩ := semidirect_transport φ (MulEquiv.refl _) eP
    exact ⟨φ', qmk_eq_of_mulEquiv (eG.trans eT)⟩)
  refine ⟨h.1, h.2.trans ?_⟩
  rwa [← Nat.card_eq_fintype_card]

-- Bound on n_3 = 1 classes when Sylow-2 is elementary abelian C_2^a (at most 2!)
private lemma ncard_n3_one_elemAb {a : ℕ} (ha : 0 < a) (S : Set FiniteGrp.{0})
    (hS : ∀ G ∈ S, ∃ (P : Subgroup G), Nonempty (P ≃* (Fin a → Multiplicative (ZMod 2))) ∧
      ∃ φ : P →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] P)) :
    (Quotient.mk grpSetoid '' S).Finite ∧ (Quotient.mk grpSetoid '' S).ncard ≤ 2 := by
  let V := Fin a → Multiplicative (ZMod 2)
  let φ0 : V →* MulAut (Multiplicative (ZMod 3)) := 1
  let φ1 : V →* MulAut (Multiplicative (ZMod 3)) :=
    { toFun := fun v => mulAut3EquivZMod2.symm (v ⟨0, ha⟩)
      map_one' := by change mulAut3EquivZMod2.symm 1 = 1; exact map_one _
      map_mul' := fun u v => by
        change mulAut3EquivZMod2.symm (u ⟨0, ha⟩ * v ⟨0, ha⟩) = _
        exact map_mul _ _ _ }
  haveI := finite_semidirect φ0
  haveI := finite_semidirect φ1
  let mkG : Fin 2 → Quotient grpSetoid
    | 0 => Quotient.mk grpSetoid (FiniteGrp.of (Multiplicative (ZMod 3) ⋊[φ0] V))
    | 1 => Quotient.mk grpSetoid (FiniteGrp.of (Multiplicative (ZMod 3) ⋊[φ1] V))
  have h := ncard_image_le_of_surj_fin (Quotient.mk grpSetoid) S mkG (fun G hG => by
    rcases hS G hG with ⟨P, ⟨eP⟩, φ, ⟨eG⟩⟩
    obtain ⟨φ', eT⟩ := semidirect_transport φ (MulEquiv.refl _) eP
    let ψ : (Fin a → ZMod 2) →+ ZMod 2 :=
      { toFun := fun x => Multiplicative.toAdd (mulAut3EquivZMod2 (φ' fun i => Multiplicative.ofAdd (x i)))
        map_zero' := by
          change Multiplicative.toAdd (mulAut3EquivZMod2 (φ' 1)) = 0
          rw [map_one, map_one]; rfl
        map_add' := fun x y => by
          have : (fun i : Fin a => Multiplicative.ofAdd ((x + y) i)) =
              (fun i => Multiplicative.ofAdd (x i)) * (fun i => Multiplicative.ofAdd (y i)) := rfl
          rw [this, map_mul, map_mul]; rfl }
    rcases elemAbelian_hom_zmod2_orbit ha ψ with hψ0 | ⟨τ, hτ⟩
    · refine ⟨0, qmk_eq_of_mulEquiv ((eG.trans eT).trans (semidirect_congr (MulEquiv.refl _) (MulEquiv.refl _) ?_))⟩
      intro v n
      have hfv : φ' v = 1 := by
        apply mulAut3EquivZMod2.injective; apply Multiplicative.toAdd.injective
        simpa [ψ] using congrFun (congrArg DFunLike.coe hψ0) (fun i => Multiplicative.toAdd (v i))
      simp [φ0, hfv]
    · let eτ : V ≃* V :=
        { toFun := fun v i => Multiplicative.ofAdd (τ.symm (fun j => Multiplicative.toAdd (v j)) i)
          invFun := fun v i => Multiplicative.ofAdd (τ (fun j => Multiplicative.toAdd (v j)) i)
          left_inv := fun v => by ext i; simp
          right_inv := fun v => by ext i; simp
          map_mul' := fun u v => by
            ext i
            have : (fun j => Multiplicative.toAdd ((u * v) j)) =
                (fun j => Multiplicative.toAdd (u j)) + (fun j => Multiplicative.toAdd (v j)) := rfl
            rw [this, map_add]; rfl }
      refine ⟨1, qmk_eq_of_mulEquiv ((eG.trans eT).trans (semidirect_congr (MulEquiv.refl _) eτ ?_))⟩
      intro v n
      have hfv : φ' v = φ1 (eτ v) := by
        apply mulAut3EquivZMod2.injective; apply Multiplicative.toAdd.injective
        simp only [φ1, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
        have h := hτ (τ.symm fun j => Multiplicative.toAdd (v j))
        simp only [AddEquiv.apply_symm_apply] at h
        simpa [ψ, eτ] using h
      simp [hfv])
  simpa using h

-- Helper: fiber-subsingleton wrapper for n_3 = 1 via predicate Pred on P
private lemma ncard_n3_one_of_pred {k : ℕ} (Pred : FiniteGrp.{0} → Prop)
    (huniq : ∀ P Q, Pred P → Pred Q → Nonempty (P ≃* Q))
    (hgen : ∀ P, Pred P → ∃ s : Fin k → P, Subgroup.closure (Set.range s) = ⊤)
    (S : Set FiniteGrp.{0})
    (hS : ∀ G ∈ S, ∃ (P : Subgroup G), Pred (FiniteGrp.of P) ∧
      ∃ φ : P →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] P)) :
    (Quotient.mk grpSetoid '' S).Finite ∧ (Quotient.mk grpSetoid '' S).ncard ≤ 2 ^ k := by
  by_cases hex : ∃ P0, Pred P0
  · rcases hex with ⟨P0, hP0⟩
    rcases hgen P0 hP0 with ⟨s, hs⟩
    exact ncard_n3_one_of_gens (a := 0) P0 s hs S (fun G hG => by
      rcases hS G hG with ⟨P, hP, φ, eG⟩
      exact ⟨P, huniq (FiniteGrp.of P) P0 hP hP0, φ, eG⟩)
  · have hmt : S = ∅ := Set.eq_empty_of_forall_notMem fun G hG => by
      rcases hS G hG with ⟨P, hP, _⟩; exact hex ⟨FiniteGrp.of P, hP⟩
    simp [hmt]

-- Helper: fiber-subsingleton wrapper for n_2 = 1, n_3 > 1 when d(P) ≤ 3 (gives ≤ 1!)
private lemma ncard_n2_one_of_pred {a : ℕ} (ha : a ≤ 4) (Pred : FiniteGrp.{0} → Prop)
    (hcard : ∀ P, Pred P → Nat.card P = 2 ^ a)
    (huniq : ∀ P Q, Pred P → Pred Q → Nonempty (P ≃* Q))
    (hnotElem : ∀ P, Pred P → a ≤ 3 ∨ ¬ ∀ x : P, x * x = 1)
    (S : Set FiniteGrp.{0})
    (hS : ∀ G ∈ S, ∃ (P : Subgroup G), Pred (FiniteGrp.of P) ∧
      ∃ α : Multiplicative (ZMod 3) →* MulAut P, α ≠ 1 ∧ Nonempty (G ≃* P ⋊[α] Multiplicative (ZMod 3))) :
    (Quotient.mk grpSetoid '' S).Finite ∧ (Quotient.mk grpSetoid '' S).ncard ≤ 1 := by
  have hsub : (Quotient.mk grpSetoid '' S).Subsingleton := by
    rintro _ ⟨G1, hG1, rfl⟩ _ ⟨G2, hG2, rfl⟩
    rcases hS G1 hG1 with ⟨P1, hP1, α1, hα1, ⟨eG1⟩⟩
    rcases hS G2 hG2 with ⟨P2, hP2, α2, hα2, ⟨eG2⟩⟩
    have heP : Nonempty (P1 ≃* P2) := huniq (FiniteGrp.of P1) (FiniteGrp.of P2) hP1 hP2
    obtain ⟨eP⟩ := heP
    let tr := semidirect_transport α1 eP (MulEquiv.refl _)
    have hα1' : tr.1 ≠ 1 := fun h1 => hα1 (by
      apply MonoidHom.ext; intro c; ext p
      have := congrArg (fun f : Multiplicative (ZMod 3) →* MulAut P2 => eP.symm (f c (eP p))) h1
      change eP.symm (eP (α1 c (eP.symm (eP p)))) = eP.symm (eP p) at this
      simpa using this)
    have hP2c : Nat.card P2 = 2 ^ a := hcard (FiniteGrp.of P2) hP2
    have hP2ne : a ≤ 3 ∨ ¬ ∀ x : P2, x * x = 1 := hnotElem (FiniteGrp.of P2) hP2
    obtain ⟨eU⟩ := unique_nontrivial_semidirect_zmod3 hP2c ha hP2ne tr.1 α2 hα1' hα2
    exact qmk_eq_of_mulEquiv ((eG1.trans tr.2).trans (eU.trans eG2.symm))
  exact ⟨hsub.finite, by rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩ <;> simp [h]⟩

-- Helper: n_2 = 1, n_3 > 1 for P = C_2^4 (gives ≤ 2!)
private lemma ncard_n2_one_elemAb4 (S : Set FiniteGrp.{0})
    (hS : ∀ G ∈ S, ∃ (P : Subgroup G), Nonempty (P ≃* (Fin 4 → Multiplicative (ZMod 2))) ∧
      ∃ α : Multiplicative (ZMod 3) →* MulAut P, α ≠ 1 ∧ Nonempty (G ≃* P ⋊[α] Multiplicative (ZMod 3))) :
    (Quotient.mk grpSetoid '' S).Finite ∧ (Quotient.mk grpSetoid '' S).ncard ≤ 2 := by
  let V := Fin 4 → Multiplicative (ZMod 2)
  let addToMul (T : AddAut (Fin 4 → ZMod 2)) : MulAut V :=
    { toFun := fun v i => Multiplicative.ofAdd (T (fun j => Multiplicative.toAdd (v j)) i)
      invFun := fun v i => Multiplicative.ofAdd (T.symm (fun j => Multiplicative.toAdd (v j)) i)
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp
      map_mul' := fun u v => by
        ext i; change Multiplicative.ofAdd (T ((fun j => Multiplicative.toAdd (u j)) +
          (fun j => Multiplicative.toAdd (v j))) i) = _
        rw [map_add]; rfl }
  let mulToAdd (F : MulAut V) : AddAut (Fin 4 → ZMod 2) :=
    { toFun := fun x i => Multiplicative.toAdd (F (fun j => Multiplicative.ofAdd (x j)) i)
      invFun := fun x i => Multiplicative.toAdd (F.symm (fun j => Multiplicative.ofAdd (x j)) i)
      left_inv := fun x => by
        ext i
        change Multiplicative.toAdd (F.symm (F fun j => Multiplicative.ofAdd (x j)) i) = x i
        rw [F.symm_apply_apply]; rfl
      right_inv := fun x => by
        ext i
        change Multiplicative.toAdd (F (F.symm fun j => Multiplicative.ofAdd (x j)) i) = x i
        rw [F.apply_symm_apply]; rfl
      map_add' := fun x y => by
        ext i; change Multiplicative.toAdd (F ((fun j => Multiplicative.ofAdd (x j)) *
          (fun j => Multiplicative.ofAdd (y j))) i) = _
        rw [map_mul]; rfl }
  have hT3_211 : ∀ c, canT211 (canT211 (canT211 c)) = c := fun c => by
    ext i; fin_cases i
    · change c 1 + (c 0 + c 1) = c 0; rw [add_left_comm, zmod2_add_self, add_zero]
    · change (c 0 + c 1) + (c 1 + (c 0 + c 1)) = c 1
      calc (c 0 + c 1) + (c 1 + (c 0 + c 1)) = (c 0 + c 0) + (c 1 + c 1) + c 1 := by abel
        _ = c 1 := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    · rfl
    · rfl
  have hT3_22 : ∀ c, canT22 (canT22 (canT22 c)) = c := fun c => by
    ext i; fin_cases i
    · change c 1 + (c 0 + c 1) = c 0; rw [add_left_comm, zmod2_add_self, add_zero]
    · change (c 0 + c 1) + (c 1 + (c 0 + c 1)) = c 1
      calc (c 0 + c 1) + (c 1 + (c 0 + c 1)) = (c 0 + c 0) + (c 1 + c 1) + c 1 := by abel
        _ = c 1 := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    · change c 3 + (c 2 + c 3) = c 2; rw [add_left_comm, zmod2_add_self, add_zero]
    · change (c 2 + c 3) + (c 3 + (c 2 + c 3)) = c 3
      calc (c 2 + c 3) + (c 3 + (c 2 + c 3)) = (c 2 + c 2) + (c 3 + c 3) + c 3 := by abel
        _ = c 3 := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
  let mkHom (T : AddAut (Fin 4 → ZMod 2)) (hT3 : ∀ c, T (T (T c)) = c) :
      Multiplicative (ZMod 3) →* MulAut V :=
    { toFun := fun c => (addToMul T) ^ (Multiplicative.toAdd c).val
      map_one' := by simp
      map_mul' := fun a b => by
        show (addToMul T) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b : ZMod 3).val =
          (addToMul T) ^ (Multiplicative.toAdd a).val * (addToMul T) ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have h3 : (addToMul T) ^ 3 = 1 := by
          ext v i
          show Multiplicative.ofAdd (T (T (T (fun j => Multiplicative.toAdd (v j)))) i) = v i
          rw [hT3]; rfl
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 3
        conv_rhs => rw [← hdiv, pow_add, pow_mul, h3, one_pow, one_mul] }
  haveI := finite_semidirect (mkHom canT211 hT3_211)
  haveI := finite_semidirect (mkHom canT22 hT3_22)
  let mkG : Fin 2 → Quotient grpSetoid
    | 0 => Quotient.mk grpSetoid (FiniteGrp.of (V ⋊[mkHom canT211 hT3_211] Multiplicative (ZMod 3)))
    | 1 => Quotient.mk grpSetoid (FiniteGrp.of (V ⋊[mkHom canT22 hT3_22] Multiplicative (ZMod 3)))
  have h := ncard_image_le_of_surj_fin (Quotient.mk grpSetoid) S mkG (fun G hG => by
    rcases hS G hG with ⟨P, ⟨eP⟩, α, hα, ⟨eG⟩⟩
    let tr := semidirect_transport α eP (MulEquiv.refl _)
    let g1 : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    have hgg : Multiplicative.toAdd (g1 * g1) = (2 : ZMod 3) := by rw [toAdd_mul]; exact zmod3_one_add_one
    let T := mulToAdd (tr.1 g1)
    have hTne : ∃ x, T x ≠ x := by
      by_contra hall; push Not at hall; apply hα
      have hg1 : tr.1 g1 = 1 := by
        ext v i; exact congrFun (hall fun j => Multiplicative.toAdd (v j)) i
      apply MonoidHom.ext; intro c; ext p
      have hc : tr.1 c = 1 := by
        rcases zmod3_eq (Multiplicative.toAdd c) with h | h | h
        · rw [show c = 1 from Multiplicative.toAdd.injective (h.trans toAdd_one.symm), map_one]
        · rw [show c = g1 from Multiplicative.toAdd.injective h, hg1]
        · rw [show c = g1 * g1 from Multiplicative.toAdd.injective (h.trans hgg.symm), map_mul, hg1, one_mul]
      have := congrArg (fun f : MulAut V => eP.symm (f (eP p))) hc
      change eP.symm (eP (α c (eP.symm (eP p)))) = eP.symm (eP p) at this
      simpa using this
    have hT3 : ∀ x, T (T (T x)) = x := fun x => by
      have hg3 : tr.1 g1 ^ 3 = 1 := by
        rw [← map_pow, show g1 ^ 3 = 1 from Multiplicative.toAdd.injective (by decide), map_one]
      ext i
      have := congrArg (fun f : MulAut V => Multiplicative.toAdd (f (fun j => Multiplicative.ofAdd (x j)) i)) hg3
      simpa [T, mulToAdd, pow_succ, pow_zero, MulAut.mul_apply] using this
    have conj_iso : ∀ (C : AddAut (Fin 4 → ZMod 2)) (hC3 : ∀ c, C (C (C c)) = c) (σ : AddAut (Fin 4 → ZMod 2)),
        (∀ x, T (σ x) = σ (C x)) →
        V ⋊[tr.1] Multiplicative (ZMod 3) ≃* V ⋊[mkHom C hC3] Multiplicative (ZMod 3) := fun C hC3 σ hσ => by
      refine semidirect_congr (addToMul σ).symm (MulEquiv.refl _) fun c v => ?_
      have hstep : ∀ u : V, (addToMul σ).symm (tr.1 g1 u) = addToMul C ((addToMul σ).symm u) := fun u => by
        apply (addToMul σ).injective; rw [MulEquiv.apply_symm_apply]
        ext i
        change T (fun j => Multiplicative.toAdd (u j)) i =
          σ (C (σ.symm fun j => Multiplicative.toAdd (u j))) i
        conv_lhs => rw [show (fun j => Multiplicative.toAdd (u j)) = σ (σ.symm fun j => Multiplicative.toAdd (u j))
          from (σ.apply_symm_apply _).symm]
        rw [hσ]
      rcases zmod3_eq (Multiplicative.toAdd c) with h | h | h
      · rw [show c = 1 from Multiplicative.toAdd.injective (h.trans toAdd_one.symm)]; simp
      · rw [show c = g1 from Multiplicative.toAdd.injective h]
        dsimp only [mkHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.refl_apply, g1]
        rw [toAdd_ofAdd, show (1 : ZMod 3).val = 1 by rfl, pow_one]
        exact hstep v
      · rw [show c = g1 * g1 from Multiplicative.toAdd.injective (h.trans hgg.symm)]
        simp only [map_mul, MulAut.mul_apply, mkHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.refl_apply,
          g1, toAdd_mul, toAdd_ofAdd, show ((1 : ZMod 3) + 1).val = 2 by rfl, pow_two]
        change (addToMul σ).symm (tr.1 g1 (tr.1 g1 v)) = addToMul C (addToMul C ((addToMul σ).symm v))
        rw [hstep, hstep]
    rcases order3_addAut_f2_4_conj T hTne hT3 with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
    · exact ⟨0, qmk_eq_of_mulEquiv ((eG.trans tr.2).trans (conj_iso canT211 hT3_211 σ hσ))⟩
    · exact ⟨1, qmk_eq_of_mulEquiv ((eG.trans tr.2).trans (conj_iso canT22 hT3_22 σ hσ))⟩)
  simpa using h

-- Generator lemmas for small abelian groups
private lemma zmod_gen1 (n : ℕ) [NeZero n] :
    ∃ s : Fin 1 → Multiplicative (ZMod n), Subgroup.closure (Set.range s) = ⊤ := by
  let s : Fin 1 → Multiplicative (ZMod n) := ![Multiplicative.ofAdd 1]
  refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
    apply Multiplicative.toAdd.injective; simp
  have hs0 : Multiplicative.ofAdd (1 : ZMod n) ∈ Set.range s := ⟨0, rfl⟩
  rw [hx]; exact Subgroup.pow_mem _ (Subgroup.subset_closure hs0) _

private lemma prod_gen {A B : Type*} [Group A] [Group B] {k l : ℕ}
    (sA : Fin k → A) (hA : Subgroup.closure (Set.range sA) = ⊤)
    (sB : Fin l → B) (hB : Subgroup.closure (Set.range sB) = ⊤) :
    ∃ s : Fin (k + l) → A × B, Subgroup.closure (Set.range s) = ⊤ := by
  let s : Fin (k + l) → A × B := Fin.addCases (fun i => (sA i, 1)) (fun j => (1, sB j))
  refine ⟨s, eq_top_iff.mpr fun ⟨a, b⟩ _ => ?_⟩
  have ha : (a, (1 : B)) ∈ Subgroup.closure (Set.range s) := by
    refine Subgroup.closure_induction (p := fun x _ => (x, (1 : B)) ∈ Subgroup.closure (Set.range s))
      ?_ (Subgroup.one_mem _)
      (fun x y _ _ hx hy => by simpa using Subgroup.mul_mem _ hx hy)
      (fun x _ hx => by simpa using Subgroup.inv_mem _ hx) (hA ▸ Subgroup.mem_top a)
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_closure ⟨Fin.castAdd l i, by simp [s]⟩
  have hb : ((1 : A), b) ∈ Subgroup.closure (Set.range s) := by
    refine Subgroup.closure_induction (p := fun y _ => ((1 : A), y) ∈ Subgroup.closure (Set.range s))
      ?_ (Subgroup.one_mem _)
      (fun x y _ _ hx hy => by simpa using Subgroup.mul_mem _ hx hy)
      (fun x _ hx => by simpa using Subgroup.inv_mem _ hx) (hB ▸ Subgroup.mem_top b)
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure ⟨Fin.natAdd k j, by simp [s]⟩
  simpa using Subgroup.mul_mem _ ha hb

-- Upper bound 1: g 12 ≤ 5
private lemma g_12_le_5 : g 12 ≤ 5 := by
  let S := {G : FiniteGrp.{0} | Nat.card G = 12}
  let P : Fin 3 → FiniteGrp.{0} → Prop
    | 0, G => ∃ (Q : Subgroup G), Nonempty (Q ≃* Multiplicative (ZMod 4)) ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] Q)
    | 1, G => ∃ (Q : Subgroup G), Nonempty (Q ≃* (Fin 2 → Multiplicative (ZMod 2))) ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] Q)
    | 2, G => Nonempty (G ≃* alternatingGroup (Fin 4))
  let w : Fin 3 → ℕ := ![2, 2, 1]
  have hcov : ∀ G ∈ S, ∃ i : Fin 3, P i G := fun G hG => by
    rcases sylow3_trichotomy (a := 2) (Or.inl rfl) (by simpa [S] using hG) with
      ⟨Q, hQc, φ, eG⟩ | ⟨h2, _⟩ | ⟨_, eA4⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
    · rcases classify_4 hQc with e4 | e22
      · exact ⟨0, Q, e4, φ, eG⟩
      · exact ⟨1, Q, e22, φ, eG⟩
    · omega
    · exact ⟨2, eA4⟩
    · omega
    · omega
  have hfb : ∀ i : Fin 3, (Quotient.mk grpSetoid '' {G ∈ S | P i G}).Finite ∧
      (Quotient.mk grpSetoid '' {G ∈ S | P i G}).ncard ≤ w i := fun i => by
    fin_cases i
    · obtain ⟨s, hs⟩ := zmod_gen1 4
      exact ncard_n3_one_of_gens (a := 2) (Multiplicative (ZMod 4)) s hs _ (fun _ h => h.2)
    · exact ncard_n3_one_elemAb (a := 2) (by norm_num) _ (fun _ h => h.2)
    · have := ncard_image_le_of_surj_fin (Quotient.mk grpSetoid) {G ∈ S | P 2 G}
        (fun _ : Fin 1 => Quotient.mk grpSetoid (FiniteGrp.of (alternatingGroup (Fin 4))))
        (fun G h => ⟨0, qmk_eq_of_mulEquiv h.2.some⟩)
      simpa [w] using this
  calc g 12 ≤ ∑ i : Fin 3, w i :=
        ncard_image_le_of_weighted_cover _ S P w hcov (fun i => (hfb i).1) (fun i => (hfb i).2)
    _ = 5 := by decide

-- Upper bound 2: g 24 ≤ 22
private lemma g_24_le_22 : g 24 ≤ 22 := by
  let S := {G : FiniteGrp.{0} | Nat.card G = 24}
  let cls8 : Fin 5 → FiniteGrp.{0} → Prop
    | 0, P => Nonempty (P ≃* Multiplicative (ZMod 8))
    | 1, P => Nonempty (P ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2))
    | 2, P => Nonempty (P ≃* (Fin 3 → Multiplicative (ZMod 2)))
    | 3, P => Nat.card P = 8 ∧ Nonempty (HasCentralV4 P (ZMod 2) 0 0 1)
    | 4, P => Nat.card P = 8 ∧ Nonempty (HasCentralV4 P (ZMod 2) 1 1 1)
  have hcls8_cov : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 8 → ∃ j : Fin 5, cls8 j (FiniteGrp.of P) := by
    intro P _ _ hP
    by_cases hab : ∀ a b : P, a * b = b * a
    · letI : CommGroup P := { (inferInstance : Group P) with mul_comm := hab }
      rcases classify_8_abelian hP with e8 | e42 | e23
      · exact ⟨0, e8⟩
      · exact ⟨1, e42⟩
      · exact ⟨2, e23⟩
    · rcases classify_8_nonab hP hab with hD | hQ
      · exact ⟨3, hP, hD⟩
      · exact ⟨4, hP, hQ⟩
  have hcls8_card : ∀ j P, cls8 j P → Nat.card P = 8 := fun j P h => by
    fin_cases j
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_prod, ZMod.card]
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_fun, ZMod.card]
    · exact h.1
    · exact h.1
  have hcls8_uniq : ∀ j P Q, cls8 j P → cls8 j Q → Nonempty (P ≃* Q) := fun j P Q hP hQ => by
    fin_cases j
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, ZMod.card]) hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, ZMod.card]) hP.2.some hQ.2.some
  let Part : Fin 11 → FiniteGrp.{0} → Prop := fun i G =>
    if hi : i.val < 5 then
      ∃ (Q : Subgroup G), cls8 ⟨i.val, hi⟩ (FiniteGrp.of Q) ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] Q)
    else if hi2 : i.val < 10 then
      ∃ (Q : Subgroup G), cls8 ⟨i.val - 5, by omega⟩ (FiniteGrp.of Q) ∧
        ∃ α : Multiplicative (ZMod 3) →* MulAut Q, α ≠ 1 ∧ Nonempty (G ≃* Q ⋊[α] Multiplicative (ZMod 3))
    else Nonempty (G ≃* Equiv.Perm (Fin 4))
  let w : Fin 11 → ℕ := ![2, 4, 2, 4, 4, 1, 1, 1, 1, 1, 1]
  have hcov : ∀ G ∈ S, ∃ i : Fin 11, Part i G := fun G hG => by
    rcases sylow3_trichotomy (a := 3) (Or.inr (Or.inl rfl)) (by simpa [S] using hG) with
      ⟨Q, hQc, φ, eG⟩ | ⟨_, Q, hQc, α, hα, eG⟩ | ⟨h2, _⟩ | ⟨_, eS4⟩ | ⟨h4, _⟩
    · rcases hcls8_cov Q hQc with ⟨j, hj⟩
      exact ⟨⟨j.val, by omega⟩, by simp [Part, j.isLt]; exact ⟨Q, hj, φ, eG⟩⟩
    · rcases hcls8_cov Q hQc with ⟨j, hj⟩
      refine ⟨⟨j.val + 5, by omega⟩, ?_⟩
      simp only [Part, show ¬ (j.val + 5 < 5) by omega, ↓reduceDIte, show j.val + 5 < 10 by omega,
        show j.val + 5 - 5 = j.val by omega, Fin.eta]
      exact ⟨Q, hj, α, hα, eG⟩
    · omega
    · exact ⟨10, by simp [Part]; exact eS4⟩
    · omega
  have hfb : ∀ i : Fin 11, (Quotient.mk grpSetoid '' {G ∈ S | Part i G}).Finite ∧
      (Quotient.mk grpSetoid '' {G ∈ S | Part i G}).ncard ≤ w i := fun i => by
    have gen_v4_2 : ∀ {α β : ZMod 2} (P : FiniteGrp.{0}),
        Nat.card P = 8 → HasCentralV4 P (ZMod 2) α β 1 →
        ∃ s : Fin 2 → P, Subgroup.closure (Set.range s) = ⊤ := fun {α β} P hPc E => by
      let s : Fin 2 → P := ![E.x, E.y]
      have hx : E.x ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨0, rfl⟩
      have hy : E.y ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨1, rfl⟩
      refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, ZMod.card])
        E s hx hy fun a => ?_⟩
      rcases zmod2_eq a with rfl | rfl
      · simp
      · have h1 : E.toZ (Multiplicative.ofAdd (1 : ZMod 2)) = E.y * E.x * (E.x * E.y)⁻¹ := by
          rw [E.hyx]; group
        rw [h1]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hy hx) (Subgroup.inv_mem _ (Subgroup.mul_mem _ hx hy))
    fin_cases i
    · obtain ⟨s, hs⟩ := zmod_gen1 8
      exact ncard_n3_one_of_gens (a := 3) (Multiplicative (ZMod 8)) s hs _ (fun _ h => h.2)
    · obtain ⟨s1, hs1⟩ := zmod_gen1 4; obtain ⟨s2, hs2⟩ := zmod_gen1 2
      obtain ⟨s, hs⟩ := prod_gen s1 hs1 s2 hs2
      exact ncard_n3_one_of_gens (a := 3) _ s hs _ (fun _ h => h.2)
    · exact ncard_n3_one_elemAb (a := 3) (by norm_num) _ (fun _ h => h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls8 3) (hcls8_uniq 3)
        (fun P ⟨hPc, ⟨E⟩⟩ => gen_v4_2 P hPc E) _ (fun _ h => by simpa [Part] using h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls8 4) (hcls8_uniq 4)
        (fun P ⟨hPc, ⟨E⟩⟩ => gen_v4_2 P hPc E) _ (fun _ h => by simpa [Part] using h.2)
    · exact ncard_n2_one_of_pred (a := 3) (by omega) (cls8 0) (hcls8_card 0) (hcls8_uniq 0)
        (fun _ _ => Or.inl (by omega)) _ (fun _ h => by simpa [Part] using h.2)
    · exact ncard_n2_one_of_pred (a := 3) (by omega) (cls8 1) (hcls8_card 1) (hcls8_uniq 1)
        (fun _ _ => Or.inl (by omega)) _ (fun _ h => by simpa [Part] using h.2)
    · exact ncard_n2_one_of_pred (a := 3) (by omega) (cls8 2) (hcls8_card 2) (hcls8_uniq 2)
        (fun _ _ => Or.inl (by omega)) _ (fun _ h => by simpa [Part] using h.2)
    · exact ncard_n2_one_of_pred (a := 3) (by omega) (cls8 3) (hcls8_card 3) (hcls8_uniq 3)
        (fun _ _ => Or.inl (by omega)) _ (fun _ h => by simpa [Part] using h.2)
    · exact ncard_n2_one_of_pred (a := 3) (by omega) (cls8 4) (hcls8_card 4) (hcls8_uniq 4)
        (fun _ _ => Or.inl (by omega)) _ (fun _ h => by simpa [Part] using h.2)
    · have := ncard_image_le_of_surj_fin (Quotient.mk grpSetoid) {G ∈ S | Part 10 G}
        (fun _ : Fin 1 => Quotient.mk grpSetoid (FiniteGrp.of (Equiv.Perm (Fin 4))))
        (fun G h => ⟨0, qmk_eq_of_mulEquiv (Classical.choice (by simpa [Part] using h.2 : Nonempty (G ≃* Equiv.Perm (Fin 4))))⟩)
      simpa [w] using this
  calc g 24 ≤ ∑ i : Fin 11, w i :=
        ncard_image_le_of_weighted_cover _ S Part w hcov (fun i => (hfb i).1) (fun i => (hfb i).2)
    _ = 22 := by decide

-- Upper bound 3: g 48 ≤ 87
private lemma g_48_le_87 : g 48 ≤ 87 := by
  let S := {G : FiniteGrp.{0} | Nat.card G = 48}
  let cls16 : Fin 14 → FiniteGrp.{0} → Prop
    | 0, P => Nonempty (P ≃* Multiplicative (ZMod 16))
    | 1, P => Nonempty (P ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2))
    | 2, P => Nonempty (P ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 4))
    | 3, P => Nonempty (P ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
    | 4, P => Nonempty (P ≃* (Fin 4 → Multiplicative (ZMod 2)))
    | 5, P => Nat.card P = 16 ∧ Nonempty (HasCyc8Ext P 7 0)
    | 6, P => Nat.card P = 16 ∧ Nonempty (HasCyc8Ext P 7 4)
    | 7, P => Nat.card P = 16 ∧ Nonempty (HasCyc8Ext P 3 0)
    | 8, P => Nat.card P = 16 ∧ Nonempty (HasCentralV4 P (ZMod 4) 0 0 2)
    | 9, P => Nat.card P = 16 ∧ Nonempty (HasCentralV4 P (ZMod 4) 0 1 2)
    | 10, P => Nat.card P = 16 ∧ Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (0, 0) (0, 0) (1, 0))
    | 11, P => Nat.card P = 16 ∧ Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (1, 0) (1, 0) (1, 0))
    | 12, P => Nat.card P = 16 ∧ Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (0, 0) (0, 1) (1, 0))
    | 13, P => Nat.card P = 16 ∧ Nonempty (HasCentralV4 P (ZMod 2 × ZMod 2) (1, 0) (0, 1) (1, 0))
  have hcls16_cov : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 16 → ∃ j : Fin 14, cls16 j (FiniteGrp.of P) := by
    intro P _ _ hP
    by_cases hab : ∀ a b : P, a * b = b * a
    · letI : CommGroup P := { (inferInstance : Group P) with mul_comm := hab }
      rcases classify_16_abelian hP with e | e | e | e | e
      · exact ⟨0, e⟩
      · exact ⟨1, e⟩
      · exact ⟨2, e⟩
      · exact ⟨3, e⟩
      · exact ⟨4, e⟩
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hpg : IsPGroup 2 P := IsPGroup.of_card (n := 4) hP
      haveI : Nontrivial P := nontrivial_of_one_lt_natCard (by omega)
      haveI : Nontrivial (Subgroup.center P) := hpg.center_nontrivial
      have hZgt : 1 < Nat.card (Subgroup.center P) := one_lt_natCard_of_nontrivial
      have hZdvd : Nat.card (Subgroup.center P) ∣ 2 ^ 4 := by
        have := Subgroup.card_subgroup_dvd_card (Subgroup.center P); rwa [hP] at this
      obtain ⟨m, hm4, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hZdvd
      interval_cases m
      · omega
      · rcases classify_16_center2 hP hm with h | h | h
        · exact ⟨5, hP, h⟩
        · exact ⟨6, hP, h⟩
        · exact ⟨7, hP, h⟩
      · rcases classify_16_center4 hP hm hab with h | h | h | h | h | h
        · exact ⟨8, hP, h⟩
        · exact ⟨9, hP, h⟩
        · exact ⟨10, hP, h⟩
        · exact ⟨11, hP, h⟩
        · exact ⟨12, hP, h⟩
        · exact ⟨13, hP, h⟩
      · exfalso; apply hab; apply abelian_of_quot_center_cyclic
        apply isCyclic_of_prime_card (p := 2)
        have := Subgroup.card_mul_index (Subgroup.center P)
        rw [Subgroup.index_eq_card, hm, hP] at this; omega
      · exfalso; apply hab; intro a b
        have htop := sg_eq_top_of_card (Subgroup.center P) (by rw [hm, hP]; norm_num)
        exact (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  have hcls16_card : ∀ j P, cls16 j P → Nat.card P = 16 := fun j P h => by
    fin_cases j
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_prod, ZMod.card]
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_prod, ZMod.card]
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_prod, ZMod.card]
    · rw [Nat.card_congr h.some.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_fun, ZMod.card]
    all_goals exact h.1
  have hcls16_uniq : ∀ j P Q, cls16 j P → cls16 j Q → Nonempty (P ≃* Q) := fun j P Q hP hQ => by
    fin_cases j
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact ⟨hP.some.trans hQ.some.symm⟩
    · exact cyc8Ext_mulEquiv hP.1 hQ.1 hP.2.some hQ.2.some
    · exact cyc8Ext_mulEquiv hP.1 hQ.1 hP.2.some hQ.2.some
    · exact cyc8Ext_mulEquiv hP.1 hQ.1 hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, ZMod.card]) hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, ZMod.card]) hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]) hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]) hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]) hP.2.some hQ.2.some
    · exact centralV4_mulEquiv (by rw [hP.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
        (by rw [hQ.1]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]) hP.2.some hQ.2.some
  have hcls16_notElem : ∀ j : Fin 14, j ≠ 4 → ∀ P, cls16 j P → ¬ ∀ x : P, x * x = 1 := fun j hj P hP hsq => by
    have hcyc_ne : ∀ {k r : ℕ}, HasCyc8Ext P k r → False := fun E => by
      have hd : orderOf E.x ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hsq E.x)
      rw [E.hx_ord] at hd; omega
    fin_cases j
    · have e := hP.some
      have := hsq (e.symm (Multiplicative.ofAdd (1 : ZMod 16)))
      rw [← map_mul] at this
      have h1 := congrArg Multiplicative.toAdd (e.symm.injective (this.trans (map_one e.symm).symm))
      revert h1; decide
    · have e := hP.some
      have := hsq (e.symm (Multiplicative.ofAdd (1 : ZMod 8), 1))
      rw [← map_mul] at this
      have h1 := congrArg (fun p => Multiplicative.toAdd p.1) (e.symm.injective (this.trans (map_one e.symm).symm))
      revert h1; decide
    · have e := hP.some
      have := hsq (e.symm (Multiplicative.ofAdd (1 : ZMod 4), 1))
      rw [← map_mul] at this
      have h1 := congrArg (fun p => Multiplicative.toAdd p.1) (e.symm.injective (this.trans (map_one e.symm).symm))
      revert h1; decide
    · have e := hP.some
      have := hsq (e.symm (Multiplicative.ofAdd (1 : ZMod 4), 1, 1))
      rw [← map_mul] at this
      have h1 := congrArg (fun p => Multiplicative.toAdd p.1) (e.symm.injective (this.trans (map_one e.symm).symm))
      revert h1; decide
    · exact hj rfl
    · exact hcyc_ne hP.2.some
    · exact hcyc_ne hP.2.some
    · exact hcyc_ne hP.2.some
    · exact centralV4_nonab (by decide) hP.2.some hsq
    · exact centralV4_nonab (by decide) hP.2.some hsq
    · exact centralV4_nonab (by decide) hP.2.some hsq
    · exact centralV4_nonab (by decide) hP.2.some hsq
    · exact centralV4_nonab (by decide) hP.2.some hsq
    · exact centralV4_nonab (by decide) hP.2.some hsq
  let Part : Fin 29 → FiniteGrp.{0} → Prop := fun i G =>
    if hi : i.val < 14 then
      ∃ (Q : Subgroup G), cls16 ⟨i.val, hi⟩ (FiniteGrp.of Q) ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] Q)
    else if hi2 : i.val < 28 then
      ∃ (Q : Subgroup G), cls16 ⟨i.val - 14, by omega⟩ (FiniteGrp.of Q) ∧
        ∃ α : Multiplicative (ZMod 3) →* MulAut Q, α ≠ 1 ∧ Nonempty (G ≃* Q ⋊[α] Multiplicative (ZMod 3))
    else ∃ ψ : G →* Equiv.Perm (Fin 4), Function.Surjective ψ ∧ Nat.card ψ.ker = 2
  let w : Fin 29 → ℕ :=
    ![2, 4, 4, 8, 2, 4, 4, 4, 8, 4, 8, 8, 4, 4,
      1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      4]
  have hcov : ∀ G ∈ S, ∃ i : Fin 29, Part i G := fun G hG => by
    rcases sylow3_trichotomy (a := 4) (Or.inr (Or.inr rfl)) (by simpa [S] using hG) with
      ⟨Q, hQc, φ, eG⟩ | ⟨_, Q, hQc, α, hα, eG⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, ψ, hsurj, hker⟩
    · rcases hcls16_cov Q hQc with ⟨j, hj⟩
      exact ⟨⟨j.val, by omega⟩, by simp [Part, j.isLt]; exact ⟨Q, hj, φ, eG⟩⟩
    · rcases hcls16_cov Q hQc with ⟨j, hj⟩
      refine ⟨⟨j.val + 14, by omega⟩, ?_⟩
      simp only [Part, show ¬ (j.val + 14 < 14) by omega, ↓reduceDIte, show j.val + 14 < 28 by omega,
        show j.val + 14 - 14 = j.val by omega, Fin.eta]
      exact ⟨Q, hj, α, hα, eG⟩
    · omega
    · omega
    · exact ⟨28, by simp [Part]; exact ⟨ψ, hsurj, hker⟩⟩
  have hP_lo : ∀ (j : Fin 14) G, Part ⟨j.val, by omega⟩ G →
      ∃ (Q : Subgroup G), cls16 j (FiniteGrp.of Q) ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 3)), Nonempty (G ≃* Multiplicative (ZMod 3) ⋊[φ] Q) :=
    fun j G h => by dsimp only [Part] at h; rwa [dif_pos j.isLt] at h
  have hP_hi : ∀ (j : Fin 14) G, Part ⟨j.val + 14, by omega⟩ G →
      ∃ (Q : Subgroup G), cls16 j (FiniteGrp.of Q) ∧
        ∃ α : Multiplicative (ZMod 3) →* MulAut Q, α ≠ 1 ∧ Nonempty (G ≃* Q ⋊[α] Multiplicative (ZMod 3)) :=
    fun j G h => by
      dsimp only [Part] at h
      rw [dif_neg (by omega), dif_pos (by omega)] at h
      simpa using h
  have hfb : ∀ i : Fin 29, (Quotient.mk grpSetoid '' {G ∈ S | Part i G}).Finite ∧
      (Quotient.mk grpSetoid '' {G ∈ S | Part i G}).ncard ≤ w i := fun i => by
    fin_cases i
    -- n_3 = 1 (indices 0..13)
    · obtain ⟨s, hs⟩ := zmod_gen1 16
      exact ncard_n3_one_of_gens (a := 4) (Multiplicative (ZMod 16)) s hs _ (fun G h => hP_lo 0 G h.2)
    · obtain ⟨s1, hs1⟩ := zmod_gen1 8; obtain ⟨s2, hs2⟩ := zmod_gen1 2
      obtain ⟨s, hs⟩ := prod_gen s1 hs1 s2 hs2
      exact ncard_n3_one_of_gens (a := 4) _ s hs _ (fun G h => hP_lo 1 G h.2)
    · obtain ⟨s1, hs1⟩ := zmod_gen1 4; obtain ⟨s2, hs2⟩ := zmod_gen1 4
      obtain ⟨s, hs⟩ := prod_gen s1 hs1 s2 hs2
      exact ncard_n3_one_of_gens (a := 4) _ s hs _ (fun G h => hP_lo 2 G h.2)
    · obtain ⟨s1, hs1⟩ := zmod_gen1 4; obtain ⟨s2, hs2⟩ := zmod_gen1 2; obtain ⟨s3, hs3⟩ := zmod_gen1 2
      obtain ⟨s23, hs23⟩ := prod_gen s2 hs2 s3 hs3
      obtain ⟨s, hs⟩ := prod_gen s1 hs1 s23 hs23
      exact ncard_n3_one_of_gens (a := 4) _ s hs _ (fun G h => hP_lo 3 G h.2)
    · exact ncard_n3_one_elemAb (a := 4) (by norm_num) _ (fun G h => hP_lo 4 G h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls16 5) (hcls16_uniq 5)
        (fun P ⟨hPc, ⟨E⟩⟩ => ⟨![E.x, E.y], cyc8Ext_closure_eq_top hPc E⟩) _ (fun G h => hP_lo 5 G h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls16 6) (hcls16_uniq 6)
        (fun P ⟨hPc, ⟨E⟩⟩ => ⟨![E.x, E.y], cyc8Ext_closure_eq_top hPc E⟩) _ (fun G h => hP_lo 6 G h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls16 7) (hcls16_uniq 7)
        (fun P ⟨hPc, ⟨E⟩⟩ => ⟨![E.x, E.y], cyc8Ext_closure_eq_top hPc E⟩) _ (fun G h => hP_lo 7 G h.2)
    · exact ncard_n3_one_of_pred (k := 3) (cls16 8) (hcls16_uniq 8)
        (fun P ⟨hPc, ⟨E⟩⟩ => by
          let s : Fin 3 → P := ![E.x, E.y, E.toZ (Multiplicative.ofAdd 1)]
          have hz1 : E.toZ (Multiplicative.ofAdd 1) ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨2, rfl⟩
          refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, ZMod.card]) E s
            (Subgroup.subset_closure ⟨0, rfl⟩) (Subgroup.subset_closure ⟨1, rfl⟩) fun a => ?_⟩
          have h1 : E.toZ (Multiplicative.ofAdd a) = (E.toZ (Multiplicative.ofAdd 1)) ^ a.val := by
            rw [← map_pow]; congr 1; apply Multiplicative.toAdd.injective; simp
          rw [h1]; exact Subgroup.pow_mem _ hz1 _)
        _ (fun G h => hP_lo 8 G h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls16 9) (hcls16_uniq 9)
        (fun P ⟨hPc, ⟨E⟩⟩ => by
          let s : Fin 2 → P := ![E.x, E.y]
          have hy : E.y ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨1, rfl⟩
          refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, ZMod.card]) E s
            (Subgroup.subset_closure ⟨0, rfl⟩) hy fun a => ?_⟩
          have h1 : E.toZ (Multiplicative.ofAdd a) = (E.y * E.y) ^ a.val := by
            rw [E.hy2, ← map_pow]; congr 1; apply Multiplicative.toAdd.injective; simp
          rw [h1]; exact Subgroup.pow_mem _ (Subgroup.mul_mem _ hy hy) _)
        _ (fun G h => hP_lo 9 G h.2)
    · exact ncard_n3_one_of_pred (k := 3) (cls16 10) (hcls16_uniq 10)
        (fun P ⟨hPc, ⟨E⟩⟩ => by
          let s : Fin 3 → P := ![E.x, E.y, E.toZ (Multiplicative.ofAdd (0, 1))]
          have hx : E.x ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨0, rfl⟩
          have hy : E.y ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨1, rfl⟩
          have hz2 : E.toZ (Multiplicative.ofAdd (0, 1)) ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨2, rfl⟩
          have hz1 : E.toZ (Multiplicative.ofAdd (1, 0)) ∈ Subgroup.closure (Set.range s) := by
            rw [show E.toZ (Multiplicative.ofAdd (1, 0)) = E.y * E.x * (E.x * E.y)⁻¹ by rw [E.hyx]; group]
            exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hy hx) (Subgroup.inv_mem _ (Subgroup.mul_mem _ hx hy))
          refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
            E s hx hy fun ⟨a1, a2⟩ => ?_⟩
          rcases zmod2_eq a1 with rfl | rfl <;> rcases zmod2_eq a2 with rfl | rfl
          · change E.toZ (Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2)) ∈ _
            rw [ofAdd_zero, map_one]; exact Subgroup.one_mem _
          · exact hz2
          · exact hz1
          · rw [show ((1:ZMod 2),(1:ZMod 2)) = (1, 0) + (0, 1) by decide, ofAdd_add, map_mul]
            exact Subgroup.mul_mem _ hz1 hz2)
        _ (fun G h => hP_lo 10 G h.2)
    · exact ncard_n3_one_of_pred (k := 3) (cls16 11) (hcls16_uniq 11)
        (fun P ⟨hPc, ⟨E⟩⟩ => by
          let s : Fin 3 → P := ![E.x, E.y, E.toZ (Multiplicative.ofAdd (0, 1))]
          have hx : E.x ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨0, rfl⟩
          have hy : E.y ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨1, rfl⟩
          have hz2 : E.toZ (Multiplicative.ofAdd (0, 1)) ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨2, rfl⟩
          have hz1 : E.toZ (Multiplicative.ofAdd (1, 0)) ∈ Subgroup.closure (Set.range s) := by
            rw [← E.hx2]; exact Subgroup.mul_mem _ hx hx
          refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
            E s hx hy fun ⟨a1, a2⟩ => ?_⟩
          rcases zmod2_eq a1 with rfl | rfl <;> rcases zmod2_eq a2 with rfl | rfl
          · change E.toZ (Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2)) ∈ _
            rw [ofAdd_zero, map_one]; exact Subgroup.one_mem _
          · exact hz2
          · exact hz1
          · rw [show ((1:ZMod 2),(1:ZMod 2)) = (1, 0) + (0, 1) by decide, ofAdd_add, map_mul]
            exact Subgroup.mul_mem _ hz1 hz2)
        _ (fun G h => hP_lo 11 G h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls16 12) (hcls16_uniq 12)
        (fun P ⟨hPc, ⟨E⟩⟩ => by
          let s : Fin 2 → P := ![E.x, E.y]
          have hx : E.x ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨0, rfl⟩
          have hy : E.y ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨1, rfl⟩
          have hz1 : E.toZ (Multiplicative.ofAdd (1, 0)) ∈ Subgroup.closure (Set.range s) := by
            rw [show E.toZ (Multiplicative.ofAdd (1, 0)) = E.y * E.x * (E.x * E.y)⁻¹ by rw [E.hyx]; group]
            exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hy hx) (Subgroup.inv_mem _ (Subgroup.mul_mem _ hx hy))
          have hz2 : E.toZ (Multiplicative.ofAdd (0, 1)) ∈ Subgroup.closure (Set.range s) := by
            rw [← E.hy2]; exact Subgroup.mul_mem _ hy hy
          refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
            E s hx hy fun ⟨a1, a2⟩ => ?_⟩
          rcases zmod2_eq a1 with rfl | rfl <;> rcases zmod2_eq a2 with rfl | rfl
          · change E.toZ (Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2)) ∈ _
            rw [ofAdd_zero, map_one]; exact Subgroup.one_mem _
          · exact hz2
          · exact hz1
          · rw [show ((1:ZMod 2),(1:ZMod 2)) = (1, 0) + (0, 1) by decide, ofAdd_add, map_mul]
            exact Subgroup.mul_mem _ hz1 hz2)
        _ (fun G h => hP_lo 12 G h.2)
    · exact ncard_n3_one_of_pred (k := 2) (cls16 13) (hcls16_uniq 13)
        (fun P ⟨hPc, ⟨E⟩⟩ => by
          let s : Fin 2 → P := ![E.x, E.y]
          have hx : E.x ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨0, rfl⟩
          have hy : E.y ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨1, rfl⟩
          have hz1 : E.toZ (Multiplicative.ofAdd (1, 0)) ∈ Subgroup.closure (Set.range s) := by
            rw [← E.hx2]; exact Subgroup.mul_mem _ hx hx
          have hz2 : E.toZ (Multiplicative.ofAdd (0, 1)) ∈ Subgroup.closure (Set.range s) := by
            rw [← E.hy2]; exact Subgroup.mul_mem _ hy hy
          refine ⟨s, centralV4_closure_eq_top (by rw [hPc]; simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])
            E s hx hy fun ⟨a1, a2⟩ => ?_⟩
          rcases zmod2_eq a1 with rfl | rfl <;> rcases zmod2_eq a2 with rfl | rfl
          · change E.toZ (Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2)) ∈ _
            rw [ofAdd_zero, map_one]; exact Subgroup.one_mem _
          · exact hz2
          · exact hz1
          · rw [show ((1:ZMod 2),(1:ZMod 2)) = (1, 0) + (0, 1) by decide, ofAdd_add, map_mul]
            exact Subgroup.mul_mem _ hz1 hz2)
        _ (fun G h => hP_lo 13 G h.2)
    -- n_2 = 1, n_3 > 1 (indices 14..27)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 0) (hcls16_card 0) (hcls16_uniq 0)
        (fun P h => Or.inr (hcls16_notElem 0 (by decide) P h)) _ (fun G h => hP_hi 0 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 1) (hcls16_card 1) (hcls16_uniq 1)
        (fun P h => Or.inr (hcls16_notElem 1 (by decide) P h)) _ (fun G h => hP_hi 1 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 2) (hcls16_card 2) (hcls16_uniq 2)
        (fun P h => Or.inr (hcls16_notElem 2 (by decide) P h)) _ (fun G h => hP_hi 2 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 3) (hcls16_card 3) (hcls16_uniq 3)
        (fun P h => Or.inr (hcls16_notElem 3 (by decide) P h)) _ (fun G h => hP_hi 3 G h.2)
    · exact ncard_n2_one_elemAb4 _ (fun G h => hP_hi 4 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 5) (hcls16_card 5) (hcls16_uniq 5)
        (fun P h => Or.inr (hcls16_notElem 5 (by decide) P h)) _ (fun G h => hP_hi 5 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 6) (hcls16_card 6) (hcls16_uniq 6)
        (fun P h => Or.inr (hcls16_notElem 6 (by decide) P h)) _ (fun G h => hP_hi 6 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 7) (hcls16_card 7) (hcls16_uniq 7)
        (fun P h => Or.inr (hcls16_notElem 7 (by decide) P h)) _ (fun G h => hP_hi 7 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 8) (hcls16_card 8) (hcls16_uniq 8)
        (fun P h => Or.inr (hcls16_notElem 8 (by decide) P h)) _ (fun G h => hP_hi 8 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 9) (hcls16_card 9) (hcls16_uniq 9)
        (fun P h => Or.inr (hcls16_notElem 9 (by decide) P h)) _ (fun G h => hP_hi 9 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 10) (hcls16_card 10) (hcls16_uniq 10)
        (fun P h => Or.inr (hcls16_notElem 10 (by decide) P h)) _ (fun G h => hP_hi 10 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 11) (hcls16_card 11) (hcls16_uniq 11)
        (fun P h => Or.inr (hcls16_notElem 11 (by decide) P h)) _ (fun G h => hP_hi 11 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 12) (hcls16_card 12) (hcls16_uniq 12)
        (fun P h => Or.inr (hcls16_notElem 12 (by decide) P h)) _ (fun G h => hP_hi 12 G h.2)
    · exact ncard_n2_one_of_pred (a := 4) (le_refl _) (cls16 13) (hcls16_card 13) (hcls16_uniq 13)
        (fun P h => Or.inr (hcls16_notElem 13 (by decide) P h)) _ (fun G h => hP_hi 13 G h.2)
    -- Central C_2 extensions of S_4 (index 28): ≤ 4 via Coxeter normal form!
    · have hbd : (Quotient.mk grpSetoid '' {G ∈ S | Part 28 G}).ncard ≤ Fintype.card (ZMod 2 × ZMod 2) :=
        ncard_image_le_of_fiber_subsingleton (Quotient.mk grpSetoid) {G ∈ S | Part 28 G}
          (fun ac G => Nat.card G = 48 ∧ Nonempty (IsCoxeterS4Ext G ac.1 ac.2))
          (fun G ⟨hGc, hP28⟩ => by
            simp only [Part, show ¬ (28 < 14) by omega, show ¬ (28 < 28) by omega, ↓reduceDIte] at hP28
            rcases hP28 with ⟨ψ, hsurj, hker⟩
            obtain ⟨a, c, hE⟩ := exists_coxeter_of_central_s4 ψ hsurj hker
            exact ⟨(a, c), hGc, hE⟩)
          (fun ⟨a, c⟩ G1 G2 ⟨h1, ⟨E1⟩⟩ ⟨h2, ⟨E2⟩⟩ =>
            qmk_eq_of_mulEquiv (coxeter_mulEquiv h1 h2 E1 E2).some)
      have hfin : (Quotient.mk grpSetoid '' {G ∈ S | Part 28 G}).Finite := by
        classical
        let pick : ZMod 2 × ZMod 2 → Finset (Quotient grpSetoid) := fun ac =>
          if h : ∃ G : FiniteGrp.{0}, Nat.card G = 48 ∧ Nonempty (IsCoxeterS4Ext G ac.1 ac.2) then
            {Quotient.mk grpSetoid h.choose}
          else ∅
        refine (Finset.univ.biUnion pick).finite_toSet.subset ?_
        rintro _ ⟨G, ⟨hGc, hP28⟩, rfl⟩
        simp only [Part, show ¬ (28 < 14) by omega, show ¬ (28 < 28) by omega, ↓reduceDIte] at hP28
        rcases hP28 with ⟨ψ, hsurj, hker⟩
        obtain ⟨a, c, hE⟩ := exists_coxeter_of_central_s4 ψ hsurj hker
        have hex : ∃ H : FiniteGrp.{0}, Nat.card H = 48 ∧ Nonempty (IsCoxeterS4Ext H a c) := ⟨G, hGc, hE⟩
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨(a, c), ?_⟩
        dsimp only [pick]; rw [dif_pos hex, Finset.mem_singleton]
        exact qmk_eq_of_mulEquiv (coxeter_mulEquiv hGc hex.choose_spec.1 hE.some hex.choose_spec.2.some).some
      exact ⟨hfin, by simpa [w, Fintype.card_prod, ZMod.card] using hbd⟩
  calc g 48 ≤ ∑ i : Fin 29, w i :=
        ncard_image_le_of_weighted_cover _ S Part w hcov (fun i => (hfb i).1) (fun i => (hfb i).2)
    _ = 87 := by decide

end Erdos1160H3Upper

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1.H3 :=
  ⟨le_trans Erdos1160H3Upper.g_12_le_5 Erdos1160H3Lower.g_16_ge_5,
   le_trans Erdos1160H3Upper.g_24_le_22 (le_trans (by decide : 22 ≤ 24) Erdos1160H3Lower.g_32_ge_24),
   le_trans Erdos1160H3Upper.g_48_le_87 (le_trans (by decide : 87 ≤ 93) Erdos1160H3Lower.g_64_ge_93)⟩
