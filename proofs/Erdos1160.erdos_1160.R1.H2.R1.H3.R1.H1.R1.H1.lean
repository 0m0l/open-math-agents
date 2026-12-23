import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-!
Proves `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H1`:
for all `a ≥ 2`, prime `p > 2^a`, and `2^(m-1) < 2^a * p < 2^m` (`m ≥ 5`),
`g (2^a * p) ≤ g (2^(m-1))`.

- `a = 2`: `g (4*p) ≤ 4 * g 4 ≤ 8 ≤ g 16 ≤ g (2^(m-1))`.
- `a = 3`: `g (8*p) ≤ 8 * g 8 ≤ 40 ≤ 93 ≤ g 64 ≤ g (2^(m-1))`.
- `a = 4`: `g (16*p) ≤ 16 * g 16 ≤ 16 * 124 = 1984 ≤ 2048 ≤ g 256 ≤ g (2^(m-1))`,
  proving `g 16 ≤ 124` via index-2 twisted extensions `Ext2` of the 5 groups of order 8
  (`16 + 32 + (8 + 4) + 16 + 48 = 124`, collapsing involutions of `GL_3(2)` to 2 orbits).
- `a ≥ 5`: `2*a ≤ m - 1`, comparing `g (2^a * p)^6 ≤ 2^(a^3 + 5*a)` (from `OMA.PC.g_le`)
  against Higman's `sharp_parameter_lower` at `d + s = 2*a` (`d` even in all 3 mod-3 classes).

Credits:
- `93 ≤ g 64`: adapted from `Erdos1160H3Lower` in `proofs/Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3.lean`.
- `SharpFamily`, `OMA.PC.g_le`, `g_two_pow_mul_prime_le`, `classify_order_8`:
  adapted from `proofs/Erdos1160.erdos_1160.R2.H4.R1.H3.lean` (@Narden91).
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

lemma g_64_ge_93 : 93 ≤ g 64 := by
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

namespace Erdos1160.PresentationCount

open CategoryTheory

theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let G (c : S) : FiniteGrp.{0} := c.property.choose
  have rep (c : S) : Nat.card (G c) = n ∧ Quotient.mk _ (G c) = c.val :=
    c.property.choose_spec
  -- A labeled multiplication table determines the isomorphism class.
  let label (c : S) : G c ≃ Fin n := (Finite.equivFin _).trans (finCongr (rep c).1)
  let table (c : S) (x y : Fin n) := label c ((label c).symm x * (label c).symm y)
  have table_inj : Function.Injective table := by
    intro c d h
    let e : G c ≃* G d :=
      { (label c).trans (label d).symm with
        map_mul' := fun x y => by
          change (label d).symm (label c (x * y)) =
            (label d).symm (label c x) * (label d).symm (label c y)
          apply (label d).injective
          simpa [table] using congrFun (congrFun h (label c x)) (label c y) }
    apply Subtype.ext
    rw [← (rep c).2, ← (rep d).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩
  let : Finite S := Finite.of_injective table table_inj
  let cls (a : A) : S := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  -- Store the class and the code of a comparison with a representative in the family.
  let representative (c : Set.range cls) : A := c.property.choose
  let mark (c : Set.range cls) (a : A) (h : cls a = c.val) : C :=
    code a (representative c) (((inducedFunctor FiniteGrp.toGrp).mapIso
      (Classical.choice (Quotient.exact (congrArg Subtype.val
        (h.trans c.property.choose_spec.symm))))).groupIsoToMulEquiv)
  let encode (a : A) : S × C := (cls a, mark ⟨cls a, a, rfl⟩ a rfl)
  have injective : Function.Injective encode := by
    intro a b h
    have hc : cls a = cls b := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls b, b, rfl⟩ b rfl at hm
    have hr : (⟨cls a, a, rfl⟩ : Set.range cls) = ⟨cls b, b, rfl⟩ := Subtype.ext hc
    have hm' : mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls a, a, rfl⟩ b hc.symm := by
      have step (c : Set.range cls) (he : (⟨cls a, a, rfl⟩ : Set.range cls) = c)
          (hb : cls b = c.val) : mark ⟨cls a, a, rfl⟩ b hc.symm = mark c b hb := by
        subst c
        rfl
      exact hm.trans (step _ hr rfl).symm
    exact sep _ _ _ _ _ hm'
  change Nat.card A ≤ S.ncard * Nat.card C
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

end Erdos1160.PresentationCount

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The central extension built from an arbitrary biadditive map, with two visible coordinates. -/
structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base) (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  simp_all

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0, 0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x * y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x * y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

private theorem double_zero {s : ℕ} (w : Fin s → ZMod 2) : w + w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
    ⁅a, b⁆ = ⁅c, d⁆ := by
  rw [commutator_formula, commutator_formula, hac, hbd]

end BilinearExtension

end Erdos1160Growth

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val, h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem entry_fixed {t : Param d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i, j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry, hj, j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry, hi, i] using h i i

def form (t : Param d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_injective (t : Param d s) : Function.Injective (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

/-- Two homomorphisms from different presentations that agree on all coordinate fibers
agree on every element of the common central vector space. -/
theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i

/-- Projecting the images of the d generators into the elementary abelian quotient
gives a complete code for presentations mapping isomorphically into one fixed target. -/
theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := map_Z_agree e.toMonoidHom f.toMonoidHom hfix v
    exact Z_injective u (f.injective (hsame.symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

theorem triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

private instance {d s : ℕ} (t : Param d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : Nat.card (bundled t) = 2 ^ (d + s) := by
  change Nat.card (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]

theorem parameter_card {d s : ℕ} (hs : s ≤ d) :
    Nat.card (Param d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change Nat.card (Slot d s → Fin s → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  unfold Slot
  rw [Nat.card_sum, triangular_card, Nat.card_fin]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]

/-- Lower bound from the explicit family with s diagonal squares fixed to a
fiber basis. A comparison with a representative needs only d base vectors
of d bits each. -/
theorem sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d + s)) * 2 ^ (d * d) := by
  let code (a r : Param d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : Param d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    recover_of_equal_base hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.card_le_of_relative_codes bundled bundled_order code sep
  rw [parameter_card hs] at h
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

private theorem converted_bound (m d s : ℕ) (hs : s ≤ d) (horder : d + s = m)
    (hexp : 2 * m ^ 3 + (d * d) * 27 ≤ (s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((d * d) * 27)) _ (Nat.pow_pos (by decide))
  calc
    2 ^ (2 * m ^ 3) * 2 ^ ((d * d) * 27) = 2 ^ (2 * m ^ 3 + (d * d) * 27) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) := Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2 ^ m) ^ 27 * 2 ^ ((d * d) * 27)) * 2 ^ (12 * m ^ 2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

private theorem triangle_even (u : ℕ) :
    (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private theorem triangle_odd (u : ℕ) :
    (2 * u + 1) * (2 * u + 1 - 1) / 2 = (2 * u + 1) * u := by
  have h : 2 * u + 1 - 1 = 2 * u := by omega
  rw [h, show (2 * u + 1) * (2 * u) = (2 * u + 1) * u * 2 by ring, Nat.mul_div_cancel _ (by decide)]

/-- The sharp cubic and quadratic terms of Higman's lower bound, with all denominators
cleared and a single estimate valid in each of the three residue classes. -/
theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  let k := m / 3 - 1
  have cases_m : m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 := by
    dsimp [k]
    omega
  have even_pred : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rcases cases_m with h | h | h
  · apply converted_bound m (2 * (k + 1)) (k + 1) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 1) = (k + 1) * (2 * k + 1) + (k + 1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply converted_bound m (2 * (k + 1)) (k + 2) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 2) = (k + 1) * (2 * k + 1) + k := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 27 * k + 10)
    ring
  · apply converted_bound m (2 * (k + 1) + 1) (k + 2) (by omega) (by omega)
    rw [h, triangle_odd]
    have sub_id : (2 * (k + 1) + 1) * (k + 1) + (2 * (k + 1) + 1) - (k + 2) =
        (2 * (k + 1) + 1) * (k + 1) + (k + 1) := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 18 * k + 23)
    ring

end Erdos1160Growth.SharpFamily

namespace OMA.PC

instance instNeZeroOfFactPrime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- A central series `G = S 0 ≥ S 1 ≥ ... ≥ S n = ⊥` with `|S k| = p^(n-k)`, together with
chosen elements `a k ∈ S k \ S (k+1)` whose `p`-th power lies in `S (k+1)`. -/
structure PCData (p n : ℕ) (G : Type*) [Group G] where
  S : ℕ → Subgroup G
  a : ℕ → G
  S_zero : S 0 = ⊤
  S_anti : ∀ k, S (k + 1) ≤ S k
  card_S : ∀ k ≤ n, Nat.card (S k) = p ^ (n - k)
  a_mem : ∀ k, a k ∈ S k
  a_not_mem : ∀ k < n, a k ∉ S (k + 1)
  pow_mem : ∀ k, a k ^ p ∈ S (k + 1)
  central : ∀ k, ∀ g : G, ∀ x ∈ S k, g * x * g⁻¹ * x⁻¹ ∈ S (k + 1)

variable {p n : ℕ} {G : Type*} [Group G] {H : Type*} [Group H]

/-! ## M1: existence -/

/-- Every group of order `p^n` carries pc data. -/
theorem exists_pcData [Fact p.Prime] [Finite G] (hG : Nat.card G = p ^ n) :
    Nonempty (PCData p n G) := by
  have hp : p.Prime := Fact.out
  induction n generalizing G with
  | zero =>
    exact ⟨{
      S := fun _ => ⊤
      a := fun _ => 1
      S_zero := rfl
      S_anti := fun _ => le_rfl
      card_S := fun k hk => by simp [hG]
      a_mem := fun _ => Subgroup.mem_top _
      a_not_mem := fun k hk => absurd hk (by omega)
      pow_mem := fun _ => Subgroup.mem_top _
      central := fun _ _ _ _ => Subgroup.mem_top _ }⟩
  | succ n ih =>
    -- a central element of order p
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos n)
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hk]; exact dvd_pow_self p hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    rw [Subgroup.orderOf_mk] at hz
    set Z : Subgroup G := Subgroup.zpowers z with hZdef
    have hZc : Z ≤ Subgroup.center G := (Subgroup.zpowers_le).2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = p := by rw [hZdef, Nat.card_zpowers, hz]
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right hp.pos h).symm
    obtain ⟨dQ⟩ := ih hQ
    have hz1 : z ≠ 1 := by
      intro h; rw [h, orderOf_one] at hz; exact hp.one_lt.ne hz
    have hzZ : z ∈ Z := Subgroup.mem_zpowers z
    have hmk : ∀ x : G, (QuotientGroup.mk' Z x) = (x : G ⧸ Z) := fun _ => rfl
    have cardC : ∀ H : Subgroup (G ⧸ Z),
        Nat.card (H.comap (QuotientGroup.mk' Z)) = p * Nat.card H := by
      intro H
      rw [← hZcard]
      exact QuotientGroup.card_preimage_mk Z (H : Set (G ⧸ Z))
    have hSn : dQ.S n = ⊥ := by
      rw [← Subgroup.card_eq_one, dQ.card_S n le_rfl, Nat.sub_self, pow_zero]
    classical
    refine ⟨{
      S := fun k => if k ≤ n then (dQ.S k).comap (QuotientGroup.mk' Z) else ⊥
      a := fun k => if k < n then (dQ.a k).out else if k = n then z else 1
      S_zero := ?_, S_anti := ?_, card_S := ?_, a_mem := ?_, a_not_mem := ?_,
      pow_mem := ?_, central := ?_ }⟩
    · simp [dQ.S_zero]
    · intro k
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega]
        exact Subgroup.comap_mono (dQ.S_anti k)
      · simp only [h1, if_false]; exact bot_le
    · intro k hk
      by_cases h1 : k ≤ n
      · simp only [h1, if_true]
        rw [cardC, dQ.card_S k h1, ← pow_succ']
        congr 1; omega
      · simp only [h1, if_false, Subgroup.card_bot]
        rw [show n + 1 - k = 0 by omega, pow_zero]
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, le_rfl, Subgroup.mem_comap, hSn]
          exact (QuotientGroup.eq_one_iff z).2 hzZ
        · simp only [h1, h2, if_false, show ¬ k ≤ n by omega]
          exact Subgroup.one_mem _
    · intro k hk
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_not_mem k h1
      · have h2 : k = n := by omega
        subst h2
        simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
          Subgroup.mem_bot]
        exact hz1
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk]
        rw [QuotientGroup.mk_pow, QuotientGroup.out_eq']
        exact dQ.pow_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
            Subgroup.mem_bot]
          rw [← hz]; exact pow_orderOf_eq_one z
        · simp only [h1, h2, if_false, show ¬ k + 1 ≤ n by omega, one_pow]
          exact Subgroup.one_mem _
    · intro k g x hx
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap] at hx ⊢
        simpa only [map_mul, map_inv] using dQ.central k _ _ hx
      · simp only [h1, if_false, Subgroup.mem_bot]
        have hxZ : x ∈ Z := by
          by_cases h2 : k ≤ n
          · have h3 : k = n := by omega
            subst h3
            simp only [h2, if_true, Subgroup.mem_comap, hSn, Subgroup.mem_bot, hmk] at hx
            exact (QuotientGroup.eq_one_iff x).1 hx
          · simp only [h2, if_false, Subgroup.mem_bot] at hx
            rw [hx]; exact Subgroup.one_mem _
        have hxc : x ∈ Subgroup.center G := hZc hxZ
        rw [Subgroup.mem_center_iff.1 hxc g]
        group

/-! ## M2: normal forms -/

/-- The normal-form product `a 0 ^ e 0 * a 1 ^ e 1 * ... * a (n-1) ^ e (n-1)`. -/
def nf (d : PCData p n G) (e : Fin n → Fin p) : G :=
  (List.ofFn fun i : Fin n => d.a i ^ (e i : ℕ)).prod

lemma S_le (d : PCData p n G) {i j : ℕ} (h : i ≤ j) : d.S j ≤ d.S i :=
  antitone_nat_of_succ_le d.S_anti h

lemma nf_mem_of_zero [Fact p.Prime] (d : PCData p n G) {k : ℕ} (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) : nf d e ∈ d.S k := by
  unfold nf
  apply Subgroup.list_prod_mem
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i.val < k
  · simp [he i hi]
  · exact Subgroup.pow_mem _ (S_le d (not_lt.mp hi) (d.a_mem i)) _

lemma dvd_of_pow_mem [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {m : ℕ}
    (hm : d.a k ^ m ∈ d.S (k + 1)) : p ∣ m := by
  have hp : p.Prime := Fact.out
  by_contra h
  have hc : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  apply d.a_not_mem k hk
  have hg := Nat.gcd_eq_gcd_ab m p
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have : d.a k = (d.a k ^ m) ^ (Nat.gcdA m p) * (d.a k ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast, ← zpow_natCast (d.a k) p, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm _) (Subgroup.zpow_mem _ (d.pow_mem k) _)

lemma pow_mul_inj_aux [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h12 : e₁ ≤ e₂) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [pow_add, mul_assoc, mul_right_inj] at h
  have hmem : d.a k ^ c ∈ d.S (k + 1) := by
    have : d.a k ^ c = y₁ * y₂⁻¹ := by rw [h]; group
    rw [this]; exact Subgroup.mul_mem _ hy₁ (Subgroup.inv_mem _ hy₂)
  have := dvd_of_pow_mem d hk hmem
  have hc : c = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
  omega

lemma pow_mul_inj [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h1 : e₁ < p) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  rcases le_total e₁ e₂ with h12 | h12
  · exact pow_mul_inj_aux d hk h12 h2 hy₁ hy₂ h
  · exact (pow_mul_inj_aux d hk h12 h1 hy₂ hy₁ h.symm).symm

lemma update_zero_below [Fact p.Prime] {k : ℕ} (hk : k < n) (f : Fin n → Fin p)
    (hf : ∀ i : Fin n, i.val < k → f i = 0) :
    ∀ i : Fin n, i.val < k + 1 → Function.update f ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases hik : i = ⟨k, hk⟩
  · subst hik; simp
  · rw [Function.update_of_ne hik]
    exact hf i (by
      have : i.val ≠ k := fun h' => hik (Fin.ext h')
      omega)

lemma nf_split' [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  have hnat : (Fin.natAdd k (0 : Fin (m + 1))) = ⟨k, hk⟩ := Fin.ext (by simp)
  have h1 : ∀ f : Fin (k + (m + 1)) → Fin p, (∀ i : Fin (k + (m + 1)), i.val < k → f i = 0) →
      (List.ofFn fun i : Fin k =>
        d.a ↑(i.castLE (Nat.le_add_right k (m + 1))) ^
          (f (i.castLE (Nat.le_add_right k (m + 1))) : ℕ)).prod = 1 := by
    intro f hf
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hf (i.castLE (Nat.le_add_right k (m + 1))) i.isLt]
  unfold nf
  rw [List.ofFn_add (n := k) (m := m + 1), List.ofFn_add (n := k) (m := m + 1), List.prod_append, List.prod_append, h1 e he,
    h1 _ (fun i hi => update_zero_below hk e he i (by omega)), one_mul, one_mul,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hnat]
  simp only [Function.update_self, Fin.val_zero, pow_zero, one_mul]
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma nf_injective_aux [Fact p.Prime] (d : PCData p n G) :
    ∀ j k : ℕ, j + k = n → ∀ e e' : Fin n → Fin p, (∀ i : Fin n, i.val < k → e i = 0) →
      (∀ i : Fin n, i.val < k → e' i = 0) → nf d e = nf d e' → e = e' := by
  intro j
  induction j with
  | zero =>
    intro k hk e e' he he' _
    funext i
    rw [he i (by omega), he' i (by omega)]
  | succ j ih =>
    intro k hjk e e' he he' h
    have hk : k < n := by omega
    rw [nf_split' d hk e he, nf_split' d hk e' he'] at h
    have hu := fun f hf => update_zero_below (p := p) hk f hf
    have hek := pow_mul_inj d hk (e ⟨k, hk⟩).isLt (e' ⟨k, hk⟩).isLt
      (nf_mem_of_zero d _ (hu e he)) (nf_mem_of_zero d _ (hu e' he')) h
    rw [hek, mul_right_inj] at h
    have hupd := ih (k + 1) (by omega) _ _ (hu e he) (hu e' he') h
    funext i
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; exact Fin.ext hek
    · have := congrFun hupd i
      rwa [Function.update_of_ne hik, Function.update_of_ne hik] at this

theorem nf_bijective [Fact p.Prime] [Finite G] (d : PCData p n G) :
    Function.Bijective (nf d) := by
  refine Function.Injective.bijective_of_nat_card_le
    (fun e e' h => nf_injective_aux d n 0 (by omega) e e' (by simp) (by simp) h) ?_
  have := d.card_S 0 (Nat.zero_le _)
  rw [d.S_zero, Subgroup.card_top] at this
  rw [this]
  simp

theorem mem_S_iff [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n)
    (e : Fin n → Fin p) : nf d e ∈ d.S k ↔ ∀ i : Fin n, i.val < k → e i = 0 := by
  constructor
  · intro h
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hk' : k < n := by omega
      have hz := ih (by omega) (S_le d (Nat.le_succ k) h)
      have hsplit := nf_split' d hk' e hz
      have hy := nf_mem_of_zero d _ (update_zero_below hk' e hz)
      have hmem : d.a k ^ (e ⟨k, hk'⟩ : ℕ) ∈ d.S (k + 1) := by
        have : d.a k ^ (e ⟨k, hk'⟩ : ℕ) =
            nf d e * (nf d (Function.update e ⟨k, hk'⟩ 0))⁻¹ := by
          rw [hsplit]; group
        rw [this]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ hy)
      have hek : e ⟨k, hk'⟩ = 0 :=
        Fin.ext (Nat.eq_zero_of_dvd_of_lt (dvd_of_pow_mem d hk' hmem) (e _).isLt)
      intro i hi
      by_cases hik : i.val < k
      · exact hz i hik
      · have : i = ⟨k, hk'⟩ := Fin.ext (by simp; omega)
        rw [this, hek]
  · exact nf_mem_of_zero d e

theorem nf_split [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) :=
  nf_split' d hk e he


/-- Coordinates: the inverse of `nf`. -/
noncomputable def coord [Fact p.Prime] [Finite G] (d : PCData p n G) : G → (Fin n → Fin p) :=
  (Equiv.ofBijective _ (nf_bijective d)).symm

/-! ## The code of pc data -/

/-- The code space: power codes and commutator codes, as coordinate vectors. -/
abbrev Code (p n : ℕ) := (Fin n → Fin n → Fin p) × (Fin n → Fin n → Fin n → Fin p)

/-- The code: coordinates of `a i ^ p`, and for `i < j` of `(a j)⁻¹ * ((a i)⁻¹ * a j * a i)`. -/
noncomputable def code [Fact p.Prime] [Finite G] (d : PCData p n G) : Code p n :=
  (fun i => coord d (d.a i ^ p),
   fun i j => if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0)

/-- The codes that can occur. -/
def T (p n : ℕ) [Fact p.Prime] : Set (Code p n) :=
  {c | (∀ i t : Fin n, t.val ≤ i.val → c.1 i t = 0) ∧
       (∀ i j t : Fin n, (¬ i < j ∨ t.val ≤ j.val) → c.2 i j t = 0)}

/-! ## M3: rigidity -/


section RigidHelpers

theorem nf_coord [Fact p.Prime] [Finite G] (d : PCData p n G) (g : G) : nf d (coord d g) = g :=
  Equiv.ofBijective_apply_symm_apply _ (nf_bijective d) g

theorem coord_nf [Fact p.Prime] [Finite G] (d : PCData p n G) (e : Fin n → Fin p) :
    coord d (nf d e) = e :=
  Equiv.ofBijective_symm_apply_apply _ (nf_bijective d) e

theorem nf_zero [Fact p.Prime] (d : PCData p n G) : nf d 0 = 1 := by
  simp [nf]

theorem coord_one [Fact p.Prime] [Finite G] (d : PCData p n G) : coord d 1 = 0 := by
  rw [← nf_zero d, coord_nf]

theorem mem_S_coord [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n) (x : G) :
    x ∈ d.S k ↔ ∀ i : Fin n, i.val < k → coord d x i = 0 := by
  conv_lhs => rw [← nf_coord d x]
  exact mem_S_iff d hk _

theorem eq_one_of_mem_S_n [Fact p.Prime] [Finite G] (d : PCData p n G) {x : G}
    (hx : x ∈ d.S n) : x = 1 := by
  have h := (mem_S_coord d le_rfl x).1 hx
  have : coord d x = 0 := funext fun i => h i i.isLt
  rw [← nf_coord d x, this, nf_zero]

theorem upd_zero_vanish {k : ℕ} (hk : k < n) (c : Fin n → Fin p) [NeZero p]
    (hc : ∀ i : Fin n, i.val < k → c i = 0) :
    ∀ i : Fin n, i.val ≤ k → Function.update c ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases h : i = ⟨k, hk⟩
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact hc i (by have : i.val ≠ k := fun h' => h (Fin.ext h'); omega)

theorem nf_update [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (c : Fin n → Fin p)
    (hc : ∀ i : Fin n, i.val ≤ k → c i = 0) (v : ℕ) (hv : v < p) :
    nf d (Function.update c ⟨k, hk⟩ ⟨v, hv⟩) = d.a k ^ v * nf d c := by
  rw [nf_split d hk _ (fun i hi => ?_)]
  · rw [Function.update_self, Function.update_idem,
      Function.update_eq_self_iff.mpr (hc _ le_rfl).symm]
  · have hne : i ≠ ⟨k, hk⟩ := ne_of_lt (show i < ⟨k, hk⟩ from hi)
    rw [Function.update_of_ne hne]
    exact hc i hi.le

theorem decomp [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k < n) (x : G)
    (hx : x ∈ d.S k) : ∃ v < p, ∃ y ∈ d.S (k + 1), x = d.a k ^ v * y := by
  have hc : ∀ i : Fin n, i.val < k → coord d x i = 0 := (mem_S_coord d hk.le x).1 hx
  have hz := upd_zero_vanish hk (coord d x) hc
  refine ⟨(coord d x ⟨k, hk⟩).val, (coord d x ⟨k, hk⟩).isLt,
    nf d (Function.update (coord d x) ⟨k, hk⟩ 0), ?_, ?_⟩
  · rw [mem_S_iff d hk]
    intro i hi
    exact hz i (by omega)
  · rw [← nf_update d hk _ hz _ (coord d x ⟨k, hk⟩).isLt, Function.update_idem]
    simp [nf_coord]


theorem conj_mem' (d : PCData p n G) (m : ℕ) {x : G} (hx : x ∈ d.S m) (g : G) :
    g⁻¹ * x * g ∈ d.S m := by
  have := (d.S m).mul_mem (d.S_anti m (d.central m g⁻¹ x hx)) hx
  simpa [mul_assoc] using this

theorem conj_pow' (a c : G) (v : ℕ) : (a⁻¹ * c * a) ^ v = a⁻¹ * c ^ v * a := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ, ih, pow_succ]; group

theorem down_ind {P : ℕ → Prop} (k N : ℕ) (hN : P N)
    (hstep : ∀ m, k ≤ m → m < N → P (m + 1) → P m) : ∀ m, k ≤ m → m ≤ N → P m := by
  suffices ∀ d m, N - m = d → k ≤ m → m ≤ N → P m from fun m h1 h2 => this _ m rfl h1 h2
  intro d
  induction d with
  | zero =>
    intro m hd _ hm
    obtain rfl : m = N := by omega
    exact hN
  | succ d ih =>
    intro m hd hkm hm
    exact hstep m hkm (by omega) (ih (m + 1) (by omega) (by omega) (by omega))

/-- The candidate isomorphism. -/
noncomputable def phi [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G)
    (dH : PCData p n H) : G → H :=
  fun x => nf dH (coord dG x)

variable [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)

theorem phi_one : phi dG dH 1 = 1 := by
  simp only [phi, coord_one, nf_zero]

theorem phi_step {k : ℕ} (hk : k < n) {e : ℕ} (he : e < p) {y : G} (hy : y ∈ dG.S (k + 1)) :
    phi dG dH (dG.a k ^ e * y) = dH.a k ^ e * phi dG dH y := by
  have hc : ∀ i : Fin n, i.val ≤ k → coord dG y i = 0 := fun i hi =>
    (mem_S_coord dG (Nat.succ_le_of_lt hk) y).1 hy i (by omega)
  have h1 := nf_update dG hk (coord dG y) hc e he
  have h2 := nf_update dH hk (coord dG y) hc e he
  rw [nf_coord] at h1
  unfold phi
  rw [← h1, coord_nf, h2]

theorem phi_code_pow (h : code dG = code dH) {k : ℕ} (hk : k < n) :
    phi dG dH (dG.a k ^ p) = dH.a k ^ p := by
  have hc := congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  dsimp only [code] at hc
  exact (congrArg (nf dH) hc).trans (nf_coord dH _)

theorem phi_conj_gen (h : code dG = code dH) {k j : ℕ} (hkj : k < j) (hj : j < n) :
    phi dG dH ((dG.a k)⁻¹ * dG.a j * dG.a k) = (dH.a k)⁻¹ * dH.a j * dH.a k := by
  have hk : k < n := by omega
  have hc := congrFun (congrFun (congrArg Prod.snd h) ⟨k, hk⟩) ⟨j, hj⟩
  dsimp only [code] at hc
  rw [if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj),
    if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj)] at hc
  have ht : (dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k) ∈ dG.S (j + 1) := by
    have := dG.central j (dG.a k)⁻¹ (dG.a j)⁻¹ (inv_mem (dG.a_mem j))
    rw [← inv_mem_iff]
    convert this using 1
    group
  have h1 : (dG.a k)⁻¹ * dG.a j * dG.a k =
      dG.a j ^ 1 * ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) := by
    rw [pow_one, mul_inv_cancel_left]
  have h2 : phi dG dH ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) =
      (dH.a j)⁻¹ * ((dH.a k)⁻¹ * dH.a j * dH.a k) :=
    (congrArg (nf dH) hc).trans (nf_coord dH _)
  rw [h1, phi_step dG dH hj (Fact.out : p.Prime).one_lt ht, h2, pow_one, mul_inv_cancel_left]

theorem hom_base : ∀ x ∈ dG.S n, ∀ x' ∈ dG.S n,
    phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  intro x hx x' hx'
  rw [eq_one_of_mem_S_n dG hx, eq_one_of_mem_S_n dG hx', mul_one, phi_one, mul_one]

theorem hom_step (h : code dG = code dH) {k : ℕ} (hk : k < n)
    (ih : ∀ x ∈ dG.S (k + 1), ∀ x' ∈ dG.S (k + 1),
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') :
    ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k, phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  have hpow : ∀ w ∈ dG.S (k + 1), ∀ e : ℕ, phi dG dH (w ^ e) = phi dG dH w ^ e := by
    intro w hw e
    induction e with
    | zero => simp [phi_one]
    | succ e ihe => rw [pow_succ, ih _ (pow_mem hw e) _ hw, ihe, pow_succ]
  have hsig : ∀ m, k + 1 ≤ m → m ≤ n → ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k := by
    refine down_ind (P := fun m => ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k) (k + 1) n ?_ ?_
    · intro z hz
      rw [eq_one_of_mem_S_n dG hz]
      simp [phi_one]
    · intro m hkm hmn ihm z hz
      obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hmn z hz
      have e1 : (dG.a k)⁻¹ * (dG.a m ^ v * y) * dG.a k =
          ((dG.a k)⁻¹ * dG.a m * dG.a k) ^ v * ((dG.a k)⁻¹ * y * dG.a k) := by
        rw [conj_pow']; group
      have hyk : y ∈ dG.S (k + 1) := S_le dG (by omega) hy
      have hamk : dG.a m ∈ dG.S (k + 1) := S_le dG hkm (dG.a_mem m)
      rw [e1, ih _ (pow_mem (conj_mem' dG _ hamk _) v) _ (conj_mem' dG _ hyk _),
        hpow _ (conj_mem' dG _ hamk _), phi_conj_gen dG dH h (by omega) hmn, ihm y hy,
        phi_step dG dH hmn hv hy, conj_pow']
      group
  have hsig1 := hsig (k + 1) le_rfl hk
  have hsigp : ∀ e : ℕ, ∀ z ∈ dG.S (k + 1),
      phi dG dH ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) = (dH.a k ^ e)⁻¹ * phi dG dH z * dH.a k ^ e := by
    intro e
    induction e with
    | zero => intro z hz; simp
    | succ e ihe =>
      intro z hz
      have : (dG.a k ^ (e + 1))⁻¹ * z * dG.a k ^ (e + 1) =
          (dG.a k)⁻¹ * ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) * dG.a k := by
        rw [pow_succ]; group
      rw [this, hsig1 _ (conj_mem' dG _ hz _), ihe z hz, pow_succ]
      group
  intro x hx x' hx'
  obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hk x hx
  obtain ⟨v', hv', y', hy', rfl⟩ := decomp dG hk x' hx'
  have hw : (dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y' ∈ dG.S (k + 1) :=
    mul_mem (conj_mem' dG _ hy _) hy'
  have hphiw : phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
      (dH.a k ^ v')⁻¹ * phi dG dH y * dH.a k ^ v' * phi dG dH y' := by
    rw [ih _ (conj_mem' dG _ hy _) _ hy', hsigp v' y hy]
  have e1 : dG.a k ^ v * y * (dG.a k ^ v' * y') =
      dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    rw [pow_add]; group
  have key : phi dG dH (dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) =
      dH.a k ^ (v + v') * phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    by_cases hlt : v + v' < p
    · exact phi_step dG dH hk hlt hw
    · have e2 : dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
          dG.a k ^ (v + v' - p) * (dG.a k ^ p * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) := by
        rw [← mul_assoc (dG.a k ^ (v + v' - p)), ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e2, phi_step dG dH hk (by omega) (mul_mem (dG.pow_mem k) hw),
        ih _ (dG.pow_mem k) _ hw, phi_code_pow dG dH h hk, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega)]
  rw [e1, key, hphiw, phi_step dG dH hk hv hy, phi_step dG dH hk hv' hy', pow_add]
  group

end RigidHelpers

/-- Pc data with equal codes come from isomorphic groups. -/
theorem rigid [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)
    (h : code dG = code dH) : Nonempty (G ≃* H) := by
  have h0 := down_ind (P := fun k => ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k,
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') 0 n (hom_base dG dH)
    (fun _ _ hm ih => hom_step dG dH h hm ih) 0 le_rfl (Nat.zero_le n)
  have hmul : ∀ x y : G, phi dG dH (x * y) = phi dG dH x * phi dG dH y := fun x y =>
    h0 x (by rw [dG.S_zero]; exact Subgroup.mem_top x) y (by rw [dG.S_zero]; exact Subgroup.mem_top y)
  have hbij : Function.Bijective (phi dG dH) :=
    (nf_bijective dH).comp (Equiv.ofBijective _ (nf_bijective dG)).symm.bijective
  exact ⟨MulEquiv.ofBijective (⟨phi dG dH, hmul⟩ : G →ₙ* H) hbij⟩


/-! ## M4: counting -/

theorem choose_arith (n : ℕ) : 6 * (n.choose 2 + n.choose 3) + n = n ^ 3 := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction n with
  | zero => simp
  | succ m ih =>
    have := h2 m
    rw [Nat.choose_succ_succ m 2, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    nlinarith

theorem code_mem_T [Fact p.Prime] [Finite G] (d : PCData p n G) : code d ∈ T p n := by
  have hnorm : ∀ k (g x : G), x ∈ d.S k → g * x * g⁻¹ ∈ d.S k := by
    intro k g x hx
    have h1 := d.central k g x hx
    have h2 := d.S_anti k h1
    have := (d.S k).mul_mem h2 hx
    simpa [mul_assoc] using this
  have hco : ∀ (x : G) (k : ℕ), k + 1 ≤ n → x ∈ d.S (k + 1) →
      ∀ t : Fin n, t.val ≤ k → coord d x t = 0 := by
    intro x k hk hx t ht
    have h := (mem_S_iff d hk (coord d x)).1 (by
      have : nf d (coord d x) = x := (Equiv.ofBijective _ (nf_bijective d)).apply_symm_apply x
      rw [this]; exact hx)
    exact h t (by omega)
  refine ⟨?_, ?_⟩
  · intro i t ht
    exact hco _ i (by omega) (d.pow_mem i) t (by omega)
  · intro i j t h
    show (if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0) t = 0
    by_cases hij : i < j
    · rw [if_pos hij]
      have ht : t.val ≤ j.val := by
        rcases h with h | h
        · exact absurd hij h
        · exact h
      apply hco _ j (by omega) _ t ht
      have hz := d.central j (d.a i)⁻¹ (d.a j) (d.a_mem j)
      have hy := hnorm (j + 1) (d.a j)⁻¹ _ hz
      have : (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * (d.a i)⁻¹⁻¹ * (d.a j)⁻¹) * (d.a j)⁻¹⁻¹
          = (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i) := by group
      rw [this] at hy
      exact hy
    · rw [if_neg hij]; rfl

theorem sum_range_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right]; ring

theorem sum_range_choose_three (m : ℕ) : ∑ i ∈ Finset.range m, i.choose 2 = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 2]; ring

theorem card_lt_fin (m : ℕ) (j : Fin m) : ∑ i : Fin m, (if i < j then 1 else 0 : ℕ) = j.val := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun i : Fin m => i < j)) = Finset.Iio j := by
    ext x; simp
  simp [this]

theorem card_pairs (m : ℕ) :
    Fintype.card {x : Fin m × Fin m // x.1 < x.2} = m.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [card_lt_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, sum_range_choose_two]

theorem card_triples (m : ℕ) :
    Fintype.card {x : Fin m × Fin m × Fin m // x.1 < x.2.1 ∧ x.2.1 < x.2.2} = m.choose 3 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have key : ∀ t : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (if i < j ∧ j < t then 1 else 0 : ℕ) = t.val.choose 2 := by
    intro t
    rw [Finset.sum_comm]
    have : ∀ j : Fin m, ∑ i : Fin m, (if i < j ∧ j < t then 1 else 0 : ℕ)
        = if j < t then j.val else 0 := by
      intro j
      by_cases hj : j < t
      · simp only [hj, and_true, if_true]; exact card_lt_fin m j
      · simp [hj]
    simp only [this]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < t.val then j else 0) m]
    rw [← sum_range_choose_two, ← Finset.sum_filter]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
  simp only [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans (Finset.sum_comm.trans ?_)
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2) m, sum_range_choose_three]

theorem T_ncard [Fact p.Prime] : (T p n).ncard = p ^ (n.choose 2 + n.choose 3) := by
  let Φ : T p n → (({x : Fin n × Fin n // x.1 < x.2}) → Fin p) ×
      (({x : Fin n × Fin n × Fin n // x.1 < x.2.1 ∧ x.2.1 < x.2.2}) → Fin p) :=
    fun c => (fun a => c.1.1 a.1.1 a.1.2, fun b => c.1.2 b.1.1 b.1.2.1 b.1.2.2)
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro c c' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Subtype.ext
      apply Prod.ext
      · funext i t
        by_cases hit : i < t
        · exact congrFun h1 ⟨(i, t), hit⟩
        · rw [c.2.1 i t (by simpa [not_lt] using hit), c'.2.1 i t (by simpa [not_lt] using hit)]
      · funext i j t
        by_cases hb : i < j ∧ j < t
        · exact congrFun h2 ⟨(i, j, t), hb⟩
        · have : ¬ i < j ∨ t.val ≤ j.val := by
            by_cases hij : i < j
            · right; have := not_and.1 hb hij; simpa [not_lt] using this
            · left; exact hij
          rw [c.2.2 i j t this, c'.2.2 i j t this]
    · rintro ⟨f, g⟩
      refine ⟨⟨(fun i t => if h : i < t then f ⟨(i, t), h⟩ else 0,
        fun i j t => if h : i < j ∧ j < t then g ⟨(i, j, t), h⟩ else 0), ?_, ?_⟩, ?_⟩
      · intro i t ht
        have : ¬ i < t := by simpa [not_lt] using ht
        simp [this]
      · intro i j t h
        have : ¬ (i < j ∧ j < t) := by
          rintro ⟨h1, h2⟩
          rcases h with h | h
          · exact h h1
          · exact absurd h2 (by simpa [not_lt] using h)
        simp [this]
      · apply Prod.ext
        · funext ⟨⟨i, t⟩, h⟩; simp [Φ, h]
        · funext ⟨⟨i, j, t⟩, h⟩; simp [Φ, h]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective Φ hΦ)]
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, card_pairs, card_triples, pow_add]

end OMA.PC

namespace OMA.PC

open CategoryTheory

/-- The number of groups of order `p^n` is at most the number of codes. -/
theorem g_le (p n : ℕ) [Fact p.Prime] :
    Erdos1160.g (p ^ n) ≤ p ^ (n.choose 2 + n.choose 3) := by
  classical
  rw [← T_ncard (p := p) (n := n)]
  unfold Erdos1160.g
  let f : Quotient (isIsomorphicSetoid FiniteGrp.{0}) → Code p n := fun c =>
    if h : Nat.card c.out = p ^ n then code (exists_pcData h).some else 0
  -- an isomorphism in `FiniteGrp` gives equal cardinalities
  have card_eq : ∀ {X Y : FiniteGrp.{0}}, Nonempty (X ≅ Y) → Nat.card X = Nat.card Y := by
    rintro X Y ⟨e⟩
    exact Nat.card_congr ((forget FiniteGrp).mapIso e).toEquiv
  have out_card : ∀ G : FiniteGrp.{0}, Nat.card G = p ^ n →
      Nat.card (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G).out = p ^ n := by
    intro G hG
    rw [← hG]
    exact card_eq (Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · rintro _ ⟨G, hG, rfl⟩
    simp only [f, dif_pos (out_card G hG)]
    exact code_mem_T _
  · rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hf
    simp only [f, dif_pos (out_card G₁ hG₁), dif_pos (out_card G₂ hG₂)] at hf
    obtain ⟨e⟩ := rigid _ _ hf
    rw [← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₁),
      ← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₂)]
    exact Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩

end OMA.PC
namespace Erdos1160R2H4R1H3

open CategoryTheory Erdos1160

/-! ## Section 1: Finite isomorphism-class cardinality helpers -/

private def classes (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

private lemma mk_eq_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := G.toGrp) (Y := H.toGrp) e)⟩

private lemma mulEquiv_of_mk_eq {G H : FiniteGrp.{0}}
    (h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H) :
    Nonempty (G ≃* H) := by
  obtain ⟨v⟩ := Quotient.exact h
  exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso v)⟩

private lemma classes_finite (n : ℕ) : (classes n).Finite := by
  classical
  change Finite ↥(classes n)
  let rep (i : classes n) : FiniteGrp.{0} := i.property.choose
  have rep_spec (i : classes n) :
      Nat.card (rep i) = n ∧
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep i) = i.val :=
    i.property.choose_spec
  let _ (i : classes n) : Fintype (rep i) := Fintype.ofFinite _
  let e (i : classes n) : rep i ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, (rep_spec i).1])
  let tbl (i : classes n) (a b : Fin n) := e i ((e i).symm a * (e i).symm b)
  apply Finite.of_injective tbl
  intro i j h
  let u := (e i).trans (e j).symm
  have hequiv : rep i ≃* rep j :=
    { toEquiv := u
      map_mul' := fun x y => by
        apply (e j).injective
        have hh := congrFun (congrFun h (e i x)) (e i y)
        simpa [tbl, u] using hh }
  apply Subtype.ext
  rw [← (rep_spec i).2, ← (rep_spec j).2]
  exact mk_eq_of_mulEquiv hequiv

private lemma g_le_of_surj {n : ℕ} {α : Type*} [Finite α] (f : α → FiniteGrp.{0})
    (hsurj : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ a : α, Nonempty (G ≃* f a)) :
    g n ≤ Nat.card α := by
  classical
  change (classes n).ncard ≤ Nat.card α
  rw [← Nat.card_coe_set_eq]
  have hpick : ∀ c : classes n, ∃ a : α, Nonempty (c.property.choose ≃* f a) :=
    fun c => hsurj c.property.choose c.property.choose_spec.1
  let toA : classes n → α := fun c => (hpick c).choose
  refine Nat.card_le_card_of_injective toA fun c₁ c₂ h => ?_
  obtain ⟨e₁⟩ := (hpick c₁).choose_spec
  obtain ⟨e₂⟩ := (hpick c₂).choose_spec
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2,
    mk_eq_of_mulEquiv e₁, mk_eq_of_mulEquiv e₂]
  exact congrArg (fun a => Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (f a)) h

private lemma le_g_of_inj {n : ℕ} {α : Type*} [Fintype α] (f : α → FiniteGrp.{0})
    (hcard : ∀ a : α, Nat.card (f a) = n)
    (hinj : ∀ a b : α, Nonempty (f a ≃* f b) → a = b) :
    Fintype.card α ≤ g n := by
  change Fintype.card α ≤ (classes n).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  have : Finite ↥(classes n) := (classes_finite n).to_subtype
  let emb : α → classes n := fun a =>
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (f a), f a, hcard a, rfl⟩
  refine Nat.card_le_card_of_injective emb fun a b h => hinj a b ?_
  exact mulEquiv_of_mk_eq (congrArg Subtype.val h)

/-! ## Section 2: Semidirect product `ZMod p ⋊_φ P` -/

private structure SDP (p : ℕ) (P : Type) [Group P] (φ : P →* (ZMod p)ˣ) where
  x : ZMod p
  h : P

private lemma SDP.ext {p : ℕ} {P : Type} [Group P] {φ : P →* (ZMod p)ˣ}
    {a b : SDP p P φ} (hx : a.x = b.x) (hh : a.h = b.h) : a = b := by
  cases a; cases b; cases hx; cases hh; rfl

private instance instGroupSDP {p : ℕ} {P : Type} [Group P] {φ : P →* (ZMod p)ˣ} :
    Group (SDP p P φ) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.x + (φ a.h : ZMod p) * b.x, a.h * b.h⟩
  inv a := ⟨-((φ a.h⁻¹ : ZMod p) * a.x), a.h⁻¹⟩
  mul_assoc a b c := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * b.x + (φ (a.h * b.h) : ZMod p) * c.x =
        a.x + (φ a.h : ZMod p) * (b.x + (φ b.h : ZMod p) * c.x)
      rw [map_mul, Units.val_mul]
      ring
    · exact mul_assoc a.h b.h c.h
  one_mul a := by
    apply SDP.ext
    · change (0 : ZMod p) + (φ 1 : ZMod p) * a.x = a.x
      rw [map_one, Units.val_one, one_mul, zero_add]
    · exact one_mul a.h
  mul_one a := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * 0 = a.x
      rw [mul_zero, add_zero]
    · exact mul_one a.h
  inv_mul_cancel a := by
    apply SDP.ext
    · change -((φ a.h⁻¹ : ZMod p) * a.x) + (φ a.h⁻¹ : ZMod p) * a.x = 0
      ring
    · exact inv_mul_cancel a.h

private lemma sdp_equiv_prod (p : ℕ) (P : Type) [Group P] (φ : P →* (ZMod p)ˣ) :
    Nonempty (SDP p P φ ≃ ZMod p × P) :=
  ⟨{ toFun := fun s => (s.x, s.h)
     invFun := fun q => ⟨q.1, q.2⟩
     left_inv := fun ⟨_, _⟩ => rfl
     right_inv := fun ⟨_, _⟩ => rfl }⟩

private instance instFiniteSDP (p : ℕ) [NeZero p] (P : Type) [Group P] [Finite P]
    (φ : P →* (ZMod p)ˣ) : Finite (SDP p P φ) :=
  Finite.of_equiv (ZMod p × P) (sdp_equiv_prod p P φ).some.symm

private lemma card_SDP (p : ℕ) [NeZero p] (P : Type) [Group P] [Finite P]
    (φ : P →* (ZMod p)ˣ) : Nat.card (SDP p P φ) = p * Nat.card P := by
  rw [Nat.card_congr (sdp_equiv_prod p P φ).some, Nat.card_prod, Nat.card_zmod]

private def sdpCongrRight {p : ℕ} {P Q : Type} [Group P] [Group Q]
    (φ : P →* (ZMod p)ˣ) (ψ : P ≃* Q) :
    SDP p P φ ≃* SDP p Q (φ.comp ψ.symm.toMonoidHom) where
  toFun s := ⟨s.x, ψ s.h⟩
  invFun s := ⟨s.x, ψ.symm s.h⟩
  left_inv s := by apply SDP.ext <;> simp
  right_inv s := by apply SDP.ext <;> simp
  map_mul' a b := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * b.x =
        a.x + (φ (ψ.symm (ψ a.h)) : ZMod p) * b.x
      simp
    · exact map_mul ψ a.h b.h

/-! ## Section 3: Sylow splitting for `|G| = 2 ^ a * p` with `2 ^ a < p` -/

private lemma exists_sdp_of_two_pow_mul_prime {a p : ℕ} [hp : Fact p.Prime]
    (hodd : Odd p) (hlt : 2 ^ a < p) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * p) :
    ∃ (P : FiniteGrp.{0}) (φ : P →* (ZMod p)ˣ),
      Nat.card P = 2 ^ a ∧ Nonempty (G ≃* SDP p P φ) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  have hcop : Nat.Coprime p (2 ^ a) :=
    (hp.out.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)).pow_right a
  let N : Sylow p G := default
  have hfac_p : (Nat.card G).factorization p = 1 := by
    rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp.out.factorization_self, Nat.prime_two.factorization, Finsupp.single_apply]
    simp [Ne.symm hp2]
  have hNcard : Nat.card N = p := by
    rw [N.card_eq_multiplicity, hfac_p, pow_one]
  have hNidx : N.index = 2 ^ a := by
    have hmul := Subgroup.index_mul_card (N : Subgroup G)
    change N.index * Nat.card N = Nat.card G at hmul
    rw [hNcard, hG] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul
  have hsylow_card : Nat.card (Sylow p G) = 1 := by
    have hdvd : Nat.card (Sylow p G) ∣ 2 ^ a := hNidx ▸ N.card_dvd_index
    have hle : Nat.card (Sylow p G) ≤ 2 ^ a := Nat.le_of_dvd (by positivity) hdvd
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := _root_.card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hlt),
      Nat.mod_eq_of_lt hp.out.one_lt] at hmod
    exact hmod
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hsylow_card).1
  have hNnorm : (N : Subgroup G).Normal := N.normal_of_subsingleton
  let P : Sylow 2 G := default
  have hfac_2 : (Nat.card G).factorization 2 = a := by
    rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self, hp.out.factorization, Finsupp.single_apply]
    simp [hp2]
  have hPcard : Nat.card P = 2 ^ a := by
    rw [P.card_eq_multiplicity, hfac_2]
  have hinf : (N : Subgroup G) ⊓ (P : Subgroup G) = ⊥ := by
    have hd1 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) ∣ p := by
      have h := Subgroup.card_dvd_of_le
        (show (N : Subgroup G) ⊓ (P : Subgroup G) ≤ N from inf_le_left)
      rwa [hNcard] at h
    have hd2 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) ∣ 2 ^ a := by
      have h := Subgroup.card_dvd_of_le
        (show (N : Subgroup G) ⊓ (P : Subgroup G) ≤ P from inf_le_right)
      rwa [hPcard] at h
    have h1 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact (Subgroup.card_eq_one.mp h1)
  -- Pick generator g₀ of N of order p
  obtain ⟨⟨g₀, hg₀⟩, hord_sub⟩ := exists_prime_orderOf_dvd_card' p (by rw [hNcard])
  have hord : orderOf g₀ = p := by rwa [Subgroup.orderOf_mk] at hord_sub
  have hg₀_pow_p : g₀ ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one g₀
  have hpow_mod : ∀ k : ℕ, g₀ ^ k = g₀ ^ (k : ZMod p).val := by
    intro k
    rw [ZMod.val_natCast, ← hord, pow_mod_orderOf]
  let powN : ZMod p → N := fun k => ⟨g₀ ^ k.val, Subgroup.pow_mem _ hg₀ k.val⟩
  have hpowN_inj : Function.Injective powN := by
    intro k₁ k₂ h
    have heq : g₀ ^ k₁.val = g₀ ^ k₂.val := congrArg Subtype.val h
    have h1 : k₁.val < p := ZMod.val_lt k₁
    have h2 : k₂.val < p := ZMod.val_lt k₂
    apply ZMod.val_injective p
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hsub : g₀ ^ (k₂.val - k₁.val) = 1 := by
        have hmul : g₀ ^ (k₂.val - k₁.val) * g₀ ^ k₁.val = g₀ ^ k₁.val := by
          rw [← pow_add, Nat.sub_add_cancel hlt'.le, ← heq]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : p ∣ k₂.val - k₁.val := by
        have h := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hsub : g₀ ^ (k₁.val - k₂.val) = 1 := by
        have hmul : g₀ ^ (k₁.val - k₂.val) * g₀ ^ k₂.val = g₀ ^ k₂.val := by
          rw [← pow_add, Nat.sub_add_cancel hgt'.le, heq]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : p ∣ k₁.val - k₂.val := by
        have h := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hpowN_bij : Function.Bijective powN := by
    have : Fintype N := Fintype.ofFinite N
    refine (Fintype.bijective_iff_injective_and_card powN).mpr ⟨hpowN_inj, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card]
    exact hNcard.symm
  have hpow_inj : ∀ k₁ k₂ : ZMod p, g₀ ^ k₁.val = g₀ ^ k₂.val → k₁ = k₂ :=
    fun k₁ k₂ h => hpowN_inj (Subtype.ext h)
  have hpow_add : ∀ k₁ k₂ : ZMod p, g₀ ^ (k₁ + k₂).val = g₀ ^ k₁.val * g₀ ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_add, hpow_mod (k₁.val + k₂.val), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hpow_mul : ∀ k₁ k₂ : ZMod p, g₀ ^ (k₁ * k₂).val = (g₀ ^ k₁.val) ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_mul, hpow_mod (k₁.val * k₂.val), Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  -- Define conjugation character c : P → ZMod p
  let c : P → ZMod p := fun h =>
    (hpowN_bij.2 ⟨h.1 * g₀ * h.1⁻¹, hNnorm.conj_mem g₀ hg₀ h.1⟩).choose
  have hc_spec : ∀ h : P, g₀ ^ (c h).val = h.1 * g₀ * h.1⁻¹ := fun h =>
    congrArg Subtype.val (hpowN_bij.2 ⟨h.1 * g₀ * h.1⁻¹, hNnorm.conj_mem g₀ hg₀ h.1⟩).choose_spec
  have hc_ne : ∀ h : P, c h ≠ 0 := by
    intro h h0
    have h1 := hc_spec h
    rw [h0, ZMod.val_zero, pow_zero] at h1
    have hg1 : g₀ = 1 := by
      have := congrArg (fun x => h.1⁻¹ * x * h.1) h1.symm
      simpa [mul_assoc] using this
    rw [hg1, orderOf_one] at hord
    exact hp.out.ne_one hord.symm
  have hc_one : c 1 = 1 := by
    apply hpow_inj
    rw [hc_spec 1, Subgroup.coe_one, one_mul, inv_one, mul_one, ZMod.val_one, pow_one]
  have hconj_pow : ∀ (u v : G) (n : ℕ), (u * v * u⁻¹) ^ n = u * v ^ n * u⁻¹ := by
    intro u v n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pow_succ]; group
  have hc_mul : ∀ h₁ h₂ : P, c (h₁ * h₂) = c h₁ * c h₂ := by
    intro h₁ h₂
    apply hpow_inj
    rw [hc_spec (h₁ * h₂), hpow_mul, hc_spec h₁, Subgroup.coe_mul, mul_inv_rev,
      hconj_pow, hc_spec h₂]
    group
  let φ : FiniteGrp.of P →* (ZMod p)ˣ :=
    { toFun := fun h => Units.mk0 (c h) (hc_ne h)
      map_one' := Units.ext hc_one
      map_mul' := fun h₁ h₂ => Units.ext (hc_mul h₁ h₂) }
  let toG : SDP p (FiniteGrp.of P) φ →* G :=
    { toFun := fun s => g₀ ^ s.x.val * s.h.1
      map_one' := by change g₀ ^ (0 : ZMod p).val * (1 : G) = 1; simp
      map_mul' := fun a b => by
        change g₀ ^ (a.x + c a.h * b.x).val * (a.h.1 * b.h.1) =
          (g₀ ^ a.x.val * a.h.1) * (g₀ ^ b.x.val * b.h.1)
        rw [hpow_add, hpow_mul, hc_spec a.h, hconj_pow]
        group }
  have htoG_inj : Function.Injective toG := by
    intro a b hab
    change g₀ ^ a.x.val * a.h.1 = g₀ ^ b.x.val * b.h.1 at hab
    have hmem : (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val ∈ (N : Subgroup G) ⊓ (P : Subgroup G) := by
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hg₀ _))
        (Subgroup.pow_mem _ hg₀ _), ?_⟩
      have heq : (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val = b.h.1 * a.h.1⁻¹ := by
        calc (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val
            = (g₀ ^ b.x.val)⁻¹ * (g₀ ^ a.x.val * a.h.1) * a.h.1⁻¹ := by group
          _ = (g₀ ^ b.x.val)⁻¹ * (g₀ ^ b.x.val * b.h.1) * a.h.1⁻¹ := by rw [hab]
          _ = b.h.1 * a.h.1⁻¹ := by group
      rw [heq]
      exact Subgroup.mul_mem _ b.h.2 (Subgroup.inv_mem _ a.h.2)
    rw [hinf, Subgroup.mem_bot] at hmem
    have hgx : g₀ ^ a.x.val = g₀ ^ b.x.val := by
      have := congrArg (fun x => g₀ ^ b.x.val * x) hmem
      simpa [mul_assoc] using this
    have hx : a.x = b.x := hpow_inj a.x b.x hgx
    have hh : a.h = b.h := by
      apply Subtype.ext
      rw [hx] at hab
      exact mul_left_cancel hab
    exact SDP.ext hx hh
  have htoG_bij : Function.Bijective toG := by
    have : Fintype (SDP p (FiniteGrp.of P) φ) := Fintype.ofFinite _
    have : Fintype G := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card toG).mpr ⟨htoG_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_SDP, hG]
    change p * Nat.card P = 2 ^ a * p
    rw [hPcard, mul_comm]
  exact ⟨FiniteGrp.of P, φ, hPcard, ⟨(MulEquiv.ofBijective toG htoG_bij).symm⟩⟩

/-! ## Section 4: Bound `|Hom(P, (ZMod p)ˣ)| ≤ 2 ^ a` and `g (2 ^ a * p) ≤ 2 ^ a * g (2 ^ a)` -/

private lemma card_sq_eq_one_zmod_units (p : ℕ) [Fact p.Prime] :
    Nat.card {u : (ZMod p)ˣ // u ^ 2 = 1} ≤ 2 := by
  let f : {u : (ZMod p)ˣ // u ^ 2 = 1} → Bool := fun u => decide (u.1 = 1)
  have hpm : ∀ w : (ZMod p)ˣ, w ^ 2 = 1 → w = 1 ∨ w = -1 := by
    intro w hw
    have hzw : (w : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hw, Units.val_one]
    rcases sq_eq_one_iff.mp hzw with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext (by simpa using h1))
  have hinj : Function.Injective f := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    apply Subtype.ext
    rcases hpm u hu with rfl | rfl <;> rcases hpm v hv with rfl | rfl
    · rfl
    · simp [f] at heq; exact heq.symm
    · simp [f] at heq; exact heq
    · rfl
  calc Nat.card {u : (ZMod p)ˣ // u ^ 2 = 1}
      ≤ Nat.card Bool := Nat.card_le_card_of_injective f hinj
    _ = 2 := by simp

private lemma card_hom_zmod_units_le (p : ℕ) [Fact p.Prime] :
    ∀ (a : ℕ) (P : Type) [Group P] [Finite P],
      Nat.card P = 2 ^ a → Nat.card (P →* (ZMod p)ˣ) ≤ 2 ^ a := by
  classical
  intro a
  induction a with
  | zero =>
    intro P _ _ hP
    rw [pow_zero] at hP ⊢
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP).1
    have : Subsingleton (P →* (ZMod p)ˣ) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ a ih =>
    intro P _ _ hP
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hP (Nat.succ_pos a)
    have hdvd : 2 ∣ Nat.card (Subgroup.center P) := by
      rw [hk]; exact dvd_pow_self 2 hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
    rw [Subgroup.orderOf_mk] at hz
    let Z : Subgroup P := Subgroup.zpowers z
    have hZc : Z ≤ Subgroup.center P := Subgroup.zpowers_le.2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = 2 := by rw [Nat.card_zpowers, hz]
    have hQ : Nat.card (P ⧸ Z) = 2 ^ a := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hP, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h).symm
    have hz2 : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
    let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
    let ev : (P →* (ZMod p)ˣ) → U :=
      fun φ => ⟨φ z, by rw [← map_pow, hz2, map_one]⟩
    have : Finite (P →* (ZMod p)ˣ) :=
      Finite.of_injective (fun φ : P →* (ZMod p)ˣ => (φ : P → (ZMod p)ˣ)) DFunLike.coe_injective
    have : Fintype U := Fintype.ofFinite U
    have hfiber : ∀ u : U, Nat.card {φ : P →* (ZMod p)ˣ // ev φ = u} ≤ 2 ^ a := by
      intro u
      by_cases hne : Nonempty {φ : P →* (ZMod p)ˣ // ev φ = u}
      · obtain ⟨⟨φ₀, hφ₀⟩⟩ := hne
        let toQ : {φ : P →* (ZMod p)ˣ // ev φ = u} → (P ⧸ Z →* (ZMod p)ˣ) := fun ⟨φ, hφ⟩ =>
          QuotientGroup.lift Z (φ₀⁻¹ * φ) fun x hx => by
            obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            have hzeq : φ z = φ₀ z := by
              have h1 := congrArg Subtype.val hφ
              have h2 := congrArg Subtype.val hφ₀
              exact h1.trans h2.symm
            simp [MonoidHom.mul_apply, MonoidHom.inv_apply, map_zpow, hzeq]
        have : Finite (P ⧸ Z →* (ZMod p)ˣ) :=
          Finite.of_injective (fun ψ : P ⧸ Z →* (ZMod p)ˣ => (ψ : P ⧸ Z → (ZMod p)ˣ))
            DFunLike.coe_injective
        have hinj : Function.Injective toQ := by
          intro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          have hx := DFunLike.congr_fun heq (QuotientGroup.mk x)
          simp only [toQ, QuotientGroup.lift_mk, MonoidHom.mul_apply, MonoidHom.inv_apply] at hx
          exact mul_left_cancel hx
        exact (Nat.card_le_card_of_injective toQ hinj).trans (ih (P ⧸ Z) hQ)
      · have : IsEmpty {φ : P →* (ZMod p)ˣ // ev φ = u} := not_nonempty_iff.mp hne
        simp
    calc Nat.card (P →* (ZMod p)ˣ)
        = Nat.card ((u : U) × {φ : P →* (ZMod p)ˣ // ev φ = u}) :=
            (Nat.card_congr (Equiv.sigmaFiberEquiv ev)).symm
      _ = ∑ u : U, Nat.card {φ : P →* (ZMod p)ˣ // ev φ = u} := Nat.card_sigma
      _ ≤ ∑ _u : U, 2 ^ a := Finset.sum_le_sum fun u _ => hfiber u
      _ = Nat.card U * 2 ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.card_eq_fintype_card]
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_right _ (card_sq_eq_one_zmod_units p)
      _ = 2 ^ (a + 1) := by ring

private lemma g_two_pow_mul_prime_le (a p : ℕ) [hp : Fact p.Prime]
    (hodd : Odd p) (hlt : 2 ^ a < p) :
    g (2 ^ a * p) ≤ 2 ^ a * g (2 ^ a) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite ↥(classes (2 ^ a)) := (classes_finite (2 ^ a)).to_subtype
  have : Fintype ↥(classes (2 ^ a)) := Fintype.ofFinite _
  let rep (x : classes (2 ^ a)) : FiniteGrp.{0} := x.property.choose
  have (x : classes (2 ^ a)) : Finite (rep x →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : rep x →* (ZMod p)ˣ => (φ : rep x → (ZMod p)ˣ))
      DFunLike.coe_injective
  let idx := (x : classes (2 ^ a)) × (rep x →* (ZMod p)ˣ)
  let mkG : idx → FiniteGrp.{0} := fun ⟨x, φ⟩ => FiniteGrp.of (SDP p (rep x) φ)
  have hle : g (2 ^ a * p) ≤ Nat.card idx := by
    refine g_le_of_surj mkG fun G hG => ?_
    obtain ⟨P, φ, hPcard, ⟨e⟩⟩ := exists_sdp_of_two_pow_mul_prime hodd hlt G hG
    let x : classes (2 ^ a) :=
      ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) P, P, hPcard, rfl⟩
    obtain ⟨ψ⟩ := mulEquiv_of_mk_eq x.property.choose_spec.2.symm
    exact ⟨⟨x, φ.comp ψ.symm.toMonoidHom⟩, ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
  calc g (2 ^ a * p)
      ≤ Nat.card idx := hle
    _ = ∑ x : classes (2 ^ a), Nat.card (rep x →* (ZMod p)ˣ) := Nat.card_sigma
    _ ≤ ∑ _x : classes (2 ^ a), 2 ^ a :=
          Finset.sum_le_sum fun x _ => card_hom_zmod_units_le p a (rep x) x.property.choose_spec.1
    _ = Fintype.card (classes (2 ^ a)) * 2 ^ a := by simp
    _ = 2 ^ a * g (2 ^ a) := by
          rw [mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          rfl

/-! ## Section 5: Asymptotic cases `a ≥ 4` and `a = 3, m ≥ 8` -/

private lemma pc_two_pow (a : ℕ) : g (2 ^ a) ^ 6 * 2 ^ a ≤ 2 ^ (a ^ 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := OMA.PC.g_le 2 a
  calc g (2 ^ a) ^ 6 * 2 ^ a
      ≤ (2 ^ (a.choose 2 + a.choose 3)) ^ 6 * 2 ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 6)
    _ = 2 ^ (a ^ 3) := by
        rw [← pow_mul, ← pow_add, mul_comm, OMA.PC.choose_arith]


private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_cases (b : ZMod 4) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private structure DihGrp (n : ℕ) where
  r : ZMod n
  f : ZMod 2
  deriving DecidableEq

private lemma DihGrp.ext {n : ℕ} {a b : DihGrp n} (hr : a.r = b.r) (hf : a.f = b.f) :
    a = b := by
  cases a; cases b; cases hr; cases hf; rfl

private instance instGroupDihGrp (n : ℕ) : Group (DihGrp n) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + if a.f = 0 then b.r else -b.r, a.f + b.f⟩
  inv a := ⟨if a.f = 0 then -a.r else a.r, a.f⟩
  mul_assoc a b c := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩; rcases b with ⟨rb, fb⟩; rcases c with ⟨rc, fc⟩
      change (ra + if fa = 0 then rb else -rb) +
          (if fa + fb = 0 then rc else -rc) =
        ra + if fa = 0 then (rb + if fb = 0 then rc else -rc)
          else -(rb + if fb = 0 then rc else -rc)
      rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 by decide] <;> ring
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply DihGrp.ext
    · change (0 : ZMod n) + (if (0 : ZMod 2) = 0 then a.r else -a.r) = a.r
      simp
    · exact zero_add a.f
  mul_one a := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩
      change ra + (if fa = 0 then 0 else -(0 : ZMod n)) = ra
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩
      change (if fa = 0 then -ra else ra) + (if fa = 0 then ra else -ra) = 0
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · rcases a with ⟨ra, fa⟩
      change fa + fa = 0
      rcases zmod2_cases fa with rfl | rfl <;> decide

private def dihEquivProd (n : ℕ) : DihGrp n ≃ ZMod n × ZMod 2 where
  toFun s := (s.r, s.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance instFintypeDihGrp (n : ℕ) [NeZero n] : Fintype (DihGrp n) :=
  Fintype.ofEquiv (ZMod n × ZMod 2) (dihEquivProd n).symm

private lemma card_dihGrp (n : ℕ) [NeZero n] : Nat.card (DihGrp n) = 2 * n := by
  rw [Nat.card_congr (dihEquivProd n), Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_comm]

private lemma dih_rot_pow {n : ℕ} (a : ZMod n) (k : ℕ) :
    (⟨a, 0⟩ : DihGrp n) ^ k = ⟨k • a, 0⟩ := by
  induction k with
  | zero => apply DihGrp.ext <;> simp; rfl; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    apply DihGrp.ext
    · change k • a + (if (0 : ZMod 2) = 0 then a else -a) = (k + 1) • a
      simp only [↓reduceIte, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    · change (0 : ZMod 2) + 0 = 0; decide

private lemma dih_refl_sq {n : ℕ} (a : ZMod n) : (⟨a, 1⟩ : DihGrp n) ^ 2 = 1 := by
  rw [sq]
  apply DihGrp.ext
  · change a + (if (1 : ZMod 2) = 0 then a else -a) = 0; simp
  · change (1 : ZMod 2) + 1 = 0; decide


/-! ## Section 7: Classification of groups of order 8 and `g (8 * p) ≤ 28` for `p ∈ {11, 13}` -/

private structure Q8Grp where
  r : ZMod 4
  f : ZMod 2
  deriving DecidableEq

private lemma Q8Grp.ext {a b : Q8Grp} (hr : a.r = b.r) (hf : a.f = b.f) : a = b := by
  cases a; cases b; cases hr; cases hf; rfl

private instance instGroupQ8Grp : Group Q8Grp where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + (if a.f = 0 then b.r else -b.r) +
      (if a.f = 1 ∧ b.f = 1 then 2 else 0), a.f + b.f⟩
  inv a := ⟨if a.f = 0 then -a.r else a.r + 2, a.f⟩
  mul_assoc a b c := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩; rcases b with ⟨rb, fb⟩; rcases c with ⟨rc, fc⟩
      change (ra + (if fa = 0 then rb else -rb) + (if fa = 1 ∧ fb = 1 then 2 else 0)) +
          (if fa + fb = 0 then rc else -rc) +
          (if fa + fb = 1 ∧ fc = 1 then 2 else 0) =
        ra + (if fa = 0 then rb + (if fb = 0 then rc else -rc) + (if fb = 1 ∧ fc = 1 then 2 else 0)
              else -(rb + (if fb = 0 then rc else -rc) + (if fb = 1 ∧ fc = 1 then 2 else 0))) +
          (if fa = 1 ∧ fb + fc = 1 then 2 else 0)
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h2n : -(2 : ZMod 4) = 2 := by decide
      rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl <;>
        rcases zmod2_cases fc with rfl | rfl <;> simp [h11, h2n] <;> ring
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply Q8Grp.ext
    · change (0 : ZMod 4) + (if (0 : ZMod 2) = 0 then a.r else -a.r) +
          (if (0 : ZMod 2) = 1 ∧ a.f = 1 then 2 else 0) = a.r
      simp
    · exact zero_add a.f
  mul_one a := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩
      change ra + (if fa = 0 then 0 else -(0 : ZMod 4)) +
          (if fa = 1 ∧ (0 : ZMod 2) = 1 then 2 else 0) = ra
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩
      change (if fa = 0 then -ra else ra + 2) + (if fa = 0 then ra else -ra) +
          (if fa = 1 ∧ fa = 1 then 2 else 0) = 0
      rcases zmod2_cases fa with rfl | rfl
      · simp
      · simp only [one_ne_zero, ↓reduceIte, and_self]
        have h4 : (2 : ZMod 4) + 2 = 0 := by decide
        calc ra + 2 + -ra + 2 = 2 + 2 := by ring
          _ = 0 := h4
    · rcases a with ⟨ra, fa⟩
      change fa + fa = 0
      rcases zmod2_cases fa with rfl | rfl <;> decide

private def q8EquivProd : Q8Grp ≃ ZMod 4 × ZMod 2 where
  toFun s := (s.r, s.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance instFintypeQ8Grp : Fintype Q8Grp :=
  Fintype.ofEquiv (ZMod 4 × ZMod 2) q8EquivProd.symm

private lemma card_q8Grp : Nat.card Q8Grp = 8 := by
  rw [Nat.card_congr q8EquivProd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private lemma inv_mul_mem_of_index_two {P : Type*} [Group P] [Finite P]
    (R : Subgroup P) (hidx : R.index = 2) {a b : P} (ha : a ∉ R) (hb : b ∉ R) :
    a⁻¹ * b ∈ R := by
  classical
  have : Fintype (P ⧸ R) := Fintype.ofFinite _
  have hcard : Fintype.card (P ⧸ R) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have ha' : (QuotientGroup.mk a : P ⧸ R) ≠ QuotientGroup.mk 1 := by
    intro h; exact ha (by simpa [QuotientGroup.eq] using h)
  have hb' : (QuotientGroup.mk b : P ⧸ R) ≠ QuotientGroup.mk 1 := by
    intro h; exact hb (by simpa [QuotientGroup.eq] using h)
  have hab : (QuotientGroup.mk a : P ⧸ R) = QuotientGroup.mk b := by
    by_contra hne
    have h3 : ({QuotientGroup.mk 1, QuotientGroup.mk a, QuotientGroup.mk b} :
        Finset (P ⧸ R)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [ha'.symm, hb'.symm]
    have hle := Finset.card_le_univ
      ({QuotientGroup.mk 1, QuotientGroup.mk a, QuotientGroup.mk b} : Finset (P ⧸ R))
    omega
  exact QuotientGroup.eq.mp hab

private lemma pow_zmod2_add {P : Type*} [Group P] {x : P} (hx : x * x = 1) (u v : ZMod 2) :
    x ^ (u + v).val = x ^ u.val * x ^ v.val := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · simp
  · simp
  · rw [h11, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, hx]

private lemma pow_zmod4_add {P : Type*} [Group P] {x : P} (hx : x ^ 4 = 1) (u v : ZMod 4) :
    x ^ (u + v).val = x ^ u.val * x ^ v.val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ n : ℕ, x ^ (n % 4) = x ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hx, one_pow, one_mul]
  exact hmod _

private lemma classify_order_8 (P : Type) [Group P] [Finite P] (hP : Nat.card P = 8) :
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (P ≃* DihGrp 4) ∨
    Nonempty (P ≃* Q8Grp) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have hPf : Fintype.card P = 8 := by rwa [← Nat.card_eq_fintype_card]
  by_cases h8 : ∃ x : P, orderOf x = 8
  · obtain ⟨x, hx⟩ := h8
    left
    have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
    let f : Multiplicative (ZMod 8) →* P :=
      { toFun := fun k => x ^ (Multiplicative.toAdd k).val
        map_one' := by change x ^ (0 : ZMod 8).val = 1; simp
        map_mul' := fun a b => by
          change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
          rw [← pow_add, ZMod.val_add]
          conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val +
            (Multiplicative.toAdd b).val) 8, pow_add, pow_mul, hx8, one_pow, one_mul] }
    have hinj : Function.Injective f := by
      refine (injective_iff_map_eq_one f).mpr fun k hk => ?_
      have hk' : x ^ (Multiplicative.toAdd k).val = 1 := hk
      have hdvd : 8 ∣ (Multiplicative.toAdd k).val := by
        have h := orderOf_dvd_of_pow_eq_one hk'; rwa [hx] at h
      have hlt : (Multiplicative.toAdd k).val < 8 := ZMod.val_lt _
      have hz : (Multiplicative.toAdd k).val = 0 := by
        rcases eq_or_ne (Multiplicative.toAdd k).val 0 with h0 | hne
        · exact h0
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      exact Multiplicative.toAdd.injective (ZMod.val_injective 8 hz)
    have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, hPf]⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  · by_cases h2 : ∀ x : P, x ^ 2 = 1
    · right; right; left
      have hsq : ∀ x : P, x * x = 1 := fun x => by simpa [sq] using h2 x
      have hinv : ∀ x : P, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
      have hcomm : ∀ x y : P, x * y = y * x := fun x y => by
        rw [← hinv (x * y), mul_inv_rev, hinv, hinv]
      have hex1 : ∃ a : P, a ∉ ({1} : Finset P) := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (show Finset.univ ⊆ ({1} : Finset P) from fun x _ => hall x)
        simp [hPf] at this
      obtain ⟨a, ha⟩ := hex1
      have ha1 : a ≠ 1 := by simpa using ha
      have hex2 : ∃ b : P, b ∉ ({1, a} : Finset P) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card
          (show Finset.univ ⊆ ({1, a} : Finset P) from fun x _ => hall x)
        have h2c : ({1, a} : Finset P).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, hPf] at hle; omega
      obtain ⟨b, hb⟩ := hex2
      have hex3 : ∃ c : P, c ∉ ({1, a, b, a * b} : Finset P) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card
          (show Finset.univ ⊆ ({1, a, b, a * b} : Finset P) from fun x _ => hall x)
        have h4c : ({1, a, b, a * b} : Finset P).card ≤ 4 := by
          calc ({1, a, b, a * b} : Finset P).card
              ≤ ({a, b, a * b} : Finset P).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({b, a * b} : Finset P).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
            _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := b) (b := a * b); omega
        rw [Finset.card_univ, hPf] at hle; omega
      obtain ⟨c, hc⟩ := hex3
      let f : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* P :=
        { toFun := fun q =>
            let t := Multiplicative.toAdd q
            a ^ t.1.val * b ^ t.2.1.val * c ^ t.2.2.val
          map_one' := by
            change a ^ (0 : ZMod 2).val * b ^ (0 : ZMod 2).val * c ^ (0 : ZMod 2).val = 1
            simp
          map_mul' := fun q₁ q₂ => by
            let i₁ := (Multiplicative.toAdd q₁).1
            let j₁ := (Multiplicative.toAdd q₁).2.1
            let k₁ := (Multiplicative.toAdd q₁).2.2
            let i₂ := (Multiplicative.toAdd q₂).1
            let j₂ := (Multiplicative.toAdd q₂).2.1
            let k₂ := (Multiplicative.toAdd q₂).2.2
            change a ^ (i₁ + i₂).val * b ^ (j₁ + j₂).val * c ^ (k₁ + k₂).val =
              (a ^ i₁.val * b ^ j₁.val * c ^ k₁.val) * (a ^ i₂.val * b ^ j₂.val * c ^ k₂.val)
            rw [pow_zmod2_add (hsq a), pow_zmod2_add (hsq b), pow_zmod2_add (hsq c)]
            have c1 : a ^ i₂.val * b ^ j₁.val = b ^ j₁.val * a ^ i₂.val := hcomm _ _
            have c2 : a ^ i₂.val * c ^ k₁.val = c ^ k₁.val * a ^ i₂.val := hcomm _ _
            have c3 : b ^ j₂.val * c ^ k₁.val = c ^ k₁.val * b ^ j₂.val := hcomm _ _
            calc a ^ i₁.val * a ^ i₂.val * (b ^ j₁.val * b ^ j₂.val) * (c ^ k₁.val * c ^ k₂.val)
                = a ^ i₁.val * (a ^ i₂.val * b ^ j₁.val) * b ^ j₂.val * c ^ k₁.val * c ^ k₂.val := by
                    simp only [mul_assoc]
              _ = a ^ i₁.val * b ^ j₁.val * a ^ i₂.val * (b ^ j₂.val * c ^ k₁.val) * c ^ k₂.val := by
                    rw [c1]; simp only [mul_assoc]
              _ = a ^ i₁.val * b ^ j₁.val * (a ^ i₂.val * c ^ k₁.val) * b ^ j₂.val * c ^ k₂.val := by
                    rw [c3]; simp only [mul_assoc]
              _ = (a ^ i₁.val * b ^ j₁.val * c ^ k₁.val) *
                    (a ^ i₂.val * b ^ j₂.val * c ^ k₂.val) := by
                    rw [c2]; simp only [mul_assoc] }
      have hinj : Function.Injective f := by
        refine (injective_iff_map_eq_one f).mpr fun q hq => ?_
        have hq' : ∀ i j k : ZMod 2, a ^ i.val * b ^ j.val * c ^ k.val = 1 →
            (i, j, k) = (0, 0, 0) := by
          intro i j k heq
          have heq_mul : ∀ u v : P, u * v = 1 → v = u := fun u v huv => by
            rw [← hinv u]; exact inv_eq_of_mul_eq_one_right huv |>.symm
          rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
            rcases zmod2_cases k with rfl | rfl
          · rfl
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at heq
            exact absurd heq (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one] at heq
            exact absurd heq (fun h => hb (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at heq
            exact absurd (heq_mul b c heq) (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd heq ha1
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd (heq_mul a c heq) (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd (heq_mul a b heq) (fun h => hb (by simp [h]))
          · simp only [ZMod.val_one, pow_one] at heq
            exact absurd (heq_mul (a * b) c heq) (fun h => hc (by simp [h]))
        exact Multiplicative.toAdd.injective (hq' _ _ _ hq)
      have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd]; simp [hPf]⟩
      exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
    · push Not at h2
      obtain ⟨x, hx2⟩ := h2
      have hord_dvd : orderOf x ∣ 8 := hP ▸ orderOf_dvd_natCard x
      have hxord : orderOf x = 4 := by
        have hne8 : orderOf x ≠ 8 := fun h => h8 ⟨x, h⟩
        have hne1 : orderOf x ≠ 1 := fun h => hx2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
        have hne2 : orderOf x ≠ 2 := fun h => hx2 (h ▸ pow_orderOf_eq_one x)
        have hpos : 0 < orderOf x := orderOf_pos x
        have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd
        interval_cases h : orderOf x <;> simp_all
      have hx4 : x ^ 4 = 1 := hxord ▸ pow_orderOf_eq_one x
      let R : Subgroup P := Subgroup.zpowers x
      have hRcard : Nat.card R = 4 := by rw [Nat.card_zpowers, hxord]
      have hRidx : R.index = 2 := by
        have h := Subgroup.index_mul_card R
        change R.index * Nat.card R = Nat.card P at h
        rw [hRcard, hP] at h; omega
      have hRmem : ∀ g ∈ R, g = 1 ∨ g = x ∨ g = x ^ 2 ∨ g = x ^ 3 := by
        intro g hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hm : x ^ k = x ^ (k % 4).toNat := by
          have hk := Int.mul_ediv_add_emod k 4
          have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
          calc x ^ k = x ^ (4 * (k / 4) + k % 4) := by rw [hk]
            _ = (x ^ (4 : ℤ)) ^ (k / 4) * x ^ (k % 4) := by rw [zpow_add, zpow_mul]
            _ = x ^ (k % 4) := by
                have : x ^ (4 : ℤ) = 1 := by exact_mod_cast hx4
                rw [this, one_zpow, one_mul]
            _ = x ^ (k % 4).toNat := by
                conv_lhs => rw [← Int.toNat_of_nonneg hnn]
                exact zpow_natCast x _
        have hlt : (k % 4).toNat < 4 := by
          have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
          omega
        rw [hm]
        interval_cases (k % 4).toNat <;> simp
      have hex_y : ∃ y : P, y ∉ R := by
        by_contra hall; push Not at hall
        have : R = ⊤ := by ext g; exact ⟨fun _ => Subgroup.mem_top g, fun _ => hall g⟩
        rw [this, Subgroup.card_top, hP] at hRcard; omega
      obtain ⟨y, hy⟩ := hex_y
      have hy_inv : y⁻¹ ∉ R := fun h => hy (by simpa using Subgroup.inv_mem R h)
      have hy2_mem : y ^ 2 ∈ R := by
        have := inv_mul_mem_of_index_two R hRidx hy_inv hy
        simpa [sq] using this
      have ord_eq_8_of_pow4_ne : ∀ (u : P), u ^ 4 ≠ 1 → orderOf u = 8 := by
        intro u hu4
        have hdvd : orderOf u ∣ 8 := hP ▸ orderOf_dvd_natCard u
        have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < orderOf u := orderOf_pos u
        have hpow_o := pow_orderOf_eq_one u
        interval_cases ho : orderOf u
        · rw [pow_one] at hpow_o; exact absurd (by rw [hpow_o, one_pow]) hu4
        · exact absurd (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hpow_o, one_pow]) hu4
        · exact absurd hdvd (by decide)
        · exact absurd hpow_o hu4
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · rfl
      have hy2_cases : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
        rcases hRmem _ hy2_mem with h | h | h | h
        · exact Or.inl h
        · exfalso; apply h8
          refine ⟨y, ord_eq_8_of_pow4_ne y ?_⟩
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h]; exact hx2
        · exact Or.inr h
        · exfalso; apply h8
          refine ⟨y, ord_eq_8_of_pow4_ne y ?_⟩
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, ← pow_mul]
          have : x ^ 6 = x ^ 2 := by
            rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hx4, one_mul]
          rw [this]; exact hx2
      have hconj_mem : y * x * y⁻¹ ∈ R := by
        have hyx : y * x ∉ R := fun h =>
          hy (by simpa [mul_assoc] using Subgroup.mul_mem R h (Subgroup.inv_mem R (Subgroup.mem_zpowers x)))
        have hyx_inv : (y * x)⁻¹ ∉ R := fun h => hyx (by simpa using Subgroup.inv_mem R h)
        have := inv_mul_mem_of_index_two R hRidx hyx_inv hy_inv
        simpa [mul_assoc] using this
      have hconj_ord : orderOf (y * x * y⁻¹) = 4 := by
        rw [show y * x * y⁻¹ = (MulAut.conj y) x from rfl, MulEquiv.orderOf_eq, hxord]
      have hconj_cases : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 3 := by
        rcases hRmem _ hconj_mem with h | h | h | h
        · rw [h, orderOf_one] at hconj_ord; omega
        · exact Or.inl h
        · exfalso
          have : (y * x * y⁻¹) ^ 2 = 1 := by rw [h, ← pow_mul]; exact hx4
          have := orderOf_dvd_of_pow_eq_one this
          rw [hconj_ord] at this; omega
        · exact Or.inr h
      have hpow4_inj : ∀ i : ZMod 4, x ^ i.val = 1 → i = 0 := fun i hi => by
        have hdvd := orderOf_dvd_of_pow_eq_one hi
        rw [hxord] at hdvd
        have hlt := ZMod.val_lt i
        apply ZMod.val_injective 4
        rcases eq_or_ne i.val 0 with h0 | hne
        · exact h0
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      have hxy_inj : ∀ (w : P) (_ : w ∉ R) (i : ZMod 4) (j : ZMod 2),
          x ^ i.val * w ^ j.val = 1 → i = 0 ∧ j = 0 := by
        intro w hw i j hij
        rcases zmod2_cases j with rfl | rfl
        · simp only [ZMod.val_zero, pow_zero, mul_one] at hij
          exact ⟨hpow4_inj i hij, rfl⟩
        · exfalso
          simp only [ZMod.val_one, pow_one] at hij
          have : w = (x ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right hij
          rw [this] at hw
          exact hw (Subgroup.inv_mem R (Subgroup.pow_mem R (Subgroup.mem_zpowers x) _))
      -- Helper for C_4 × C_2 given commuting y' ∉ R with y'^2 = 1
      have mkC4C2 : ∀ (w : P), w ∉ R → w * x = x * w → w * w = 1 →
          Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
        intro w hw hwx hw2
        have hwxp : ∀ k : ℕ, w * x ^ k = x ^ k * w := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hwx, ← mul_assoc]
        let f : Multiplicative (ZMod 4 × ZMod 2) →* P :=
          { toFun := fun q => x ^ (Multiplicative.toAdd q).1.val * w ^ (Multiplicative.toAdd q).2.val
            map_one' := by change x ^ (0 : ZMod 4).val * w ^ (0 : ZMod 2).val = 1; simp
            map_mul' := fun q₁ q₂ => by
              let i₁ := (Multiplicative.toAdd q₁).1
              let j₁ := (Multiplicative.toAdd q₁).2
              let i₂ := (Multiplicative.toAdd q₂).1
              let j₂ := (Multiplicative.toAdd q₂).2
              change x ^ (i₁ + i₂).val * w ^ (j₁ + j₂).val =
                (x ^ i₁.val * w ^ j₁.val) * (x ^ i₂.val * w ^ j₂.val)
              rw [pow_zmod4_add hx4, pow_zmod2_add hw2]
              rcases zmod2_cases j₁ with hj₁ | hj₁
              · rw [hj₁]; simp [mul_assoc]
              · rw [hj₁]; simp only [ZMod.val_one, pow_one, mul_assoc]
                rw [← mul_assoc w (x ^ i₂.val), hwxp, mul_assoc] }
        have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun q hq => by
          have ⟨h1, h2⟩ := hxy_inj w hw _ _ hq
          exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
        have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd]; simp [hPf]⟩
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
      rcases hconj_cases with hcomm_y | hinv_y
      · right; left
        have hyx : y * x = x * y := by
          have := congrArg (· * y) hcomm_y; simpa [mul_assoc] using this
        rcases hy2_cases with hy1 | hyx2
        · exact mkC4C2 y hy hyx (by simpa [sq] using hy1)
        · let w := x⁻¹ * y
          have hw : w ∉ R := fun h => by
            have := Subgroup.mul_mem R (Subgroup.mem_zpowers x) h
            simp [w] at this; exact hy this
          have hwx : w * x = x * w := by
            dsimp [w]; rw [mul_assoc, hyx, ← mul_assoc, inv_mul_cancel, one_mul,
              ← mul_assoc, mul_inv_cancel, one_mul]
          have hw2 : w * w = 1 := by
            have hyxi : y * x⁻¹ = x⁻¹ * y := by
              calc y * x⁻¹ = x⁻¹ * (x * y) * x⁻¹ := by group
                _ = x⁻¹ * (y * x) * x⁻¹ := by rw [← hyx]
                _ = x⁻¹ * y := by group
            calc (x⁻¹ * y) * (x⁻¹ * y) = x⁻¹ * (y * x⁻¹) * y := by group
              _ = x⁻¹ * (x⁻¹ * y) * y := by rw [hyxi]
              _ = (x ^ 2)⁻¹ * y ^ 2 := by rw [sq, sq, mul_inv_rev]; group
              _ = 1 := by rw [hyx2, inv_mul_cancel]
          exact mkC4C2 w hw hwx hw2
      · have hyx : y * x = x ^ 3 * y := by
          have := congrArg (· * y) hinv_y; simpa [mul_assoc] using this
        have hpow_neg : ∀ i : ZMod 4, y * x ^ i.val = x ^ (-i).val * y := by
          intro i
          have hv1 : (1 : ZMod 4).val = 1 := by decide
          have hv2 : (2 : ZMod 4).val = 2 := by decide
          have hv3 : (3 : ZMod 4).val = 3 := by decide
          have hn1 : (-(1 : ZMod 4)).val = 3 := by decide
          have hn2 : (-(2 : ZMod 4)).val = 2 := by decide
          have hn3 : (-(3 : ZMod 4)).val = 1 := by decide
          have hyx2' : y * x ^ 2 = x ^ 2 * y := calc
            y * x ^ 2 = (y * x) * x := by rw [sq, ← mul_assoc]
            _ = (x ^ 3 * y) * x := congrArg (· * x) hyx
            _ = x ^ 3 * (y * x) := mul_assoc _ _ _
            _ = x ^ 3 * (x ^ 3 * y) := congrArg (x ^ 3 * ·) hyx
            _ = x ^ 6 * y := by rw [← mul_assoc, ← pow_add]
            _ = x ^ 2 * y := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hx4, one_mul]
          rcases zmod4_cases i with rfl | rfl | rfl | rfl
          · simp
          · rw [hv1, hn1, pow_one]; exact hyx
          · rw [hv2, hn2]; exact hyx2'
          · rw [hv3, hn3, pow_one]
            calc y * x ^ 3 = (y * x ^ 2) * x := by
                  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, ← mul_assoc]
              _ = (x ^ 2 * y) * x := congrArg (· * x) hyx2'
              _ = x ^ 2 * (y * x) := mul_assoc _ _ _
              _ = x ^ 2 * (x ^ 3 * y) := congrArg (x ^ 2 * ·) hyx
              _ = x ^ 5 * y := by rw [← mul_assoc, ← pow_add]
              _ = x * y := by
                  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hx4, one_mul, pow_one]
        rcases hy2_cases with hy1 | hyx2
        · right; right; right; left
          let f : DihGrp 4 →* P :=
            { toFun := fun s => x ^ s.r.val * y ^ s.f.val
              map_one' := by change x ^ (0 : ZMod 4).val * y ^ (0 : ZMod 2).val = 1; simp
              map_mul' := fun ⟨ra, fa⟩ ⟨rb, fb⟩ => by
                change x ^ (ra + if fa = 0 then rb else -rb).val * y ^ (fa + fb).val =
                  (x ^ ra.val * y ^ fa.val) * (x ^ rb.val * y ^ fb.val)
                rw [pow_zmod4_add hx4, pow_zmod2_add (by simpa [sq] using hy1)]
                rcases zmod2_cases fa with rfl | rfl
                · simp [mul_assoc]
                · simp only [one_ne_zero, ↓reduceIte, ZMod.val_one, pow_one, mul_assoc]
                  rw [← mul_assoc y (x ^ rb.val), hpow_neg, mul_assoc] }
          have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨r, s⟩ h => by
            have ⟨h1, h2⟩ := hxy_inj y hy r s h; exact DihGrp.ext h1 h2
          have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_dihGrp, hPf]⟩
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
        · right; right; right; right
          let f : Q8Grp →* P :=
            { toFun := fun s => x ^ s.r.val * y ^ s.f.val
              map_one' := by change x ^ (0 : ZMod 4).val * y ^ (0 : ZMod 2).val = 1; simp
              map_mul' := fun ⟨ra, fa⟩ ⟨rb, fb⟩ => by
                change x ^ (ra + (if fa = 0 then rb else -rb) +
                    (if fa = 1 ∧ fb = 1 then 2 else 0)).val * y ^ (fa + fb).val =
                  (x ^ ra.val * y ^ fa.val) * (x ^ rb.val * y ^ fb.val)
                rw [pow_zmod4_add hx4, pow_zmod4_add hx4]
                rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl
                · simp
                · simp [mul_assoc]
                · simp only [one_ne_zero, ↓reduceIte, zero_ne_one, and_false, add_zero,
                    ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one]
                  rw [mul_assoc, ← hpow_neg, ← mul_assoc]
                · have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
                  have h2v : (2 : ZMod 4).val = 2 := by decide
                  simp only [one_ne_zero, ↓reduceIte, and_self, ZMod.val_one, pow_one,
                    h11, h2v, pow_zero, mul_one]
                  calc x ^ ra.val * x ^ (-rb).val * x ^ 2
                      = x ^ ra.val * (x ^ (-rb).val * y) * y := by
                          rw [← hyx2, sq]; simp only [mul_assoc]
                    _ = x ^ ra.val * (y * x ^ rb.val) * y := by rw [hpow_neg]
                    _ = x ^ ra.val * y * (x ^ rb.val * y) := by simp only [mul_assoc] }
          have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨r, s⟩ h => by
            have ⟨h1, h2⟩ := hxy_inj y hy r s h; exact Q8Grp.ext h1 h2
          have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_q8Grp, hPf]⟩
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩


/-! ## Section 8: `8 ≤ g 16`, `g 8 ≤ 5`, `g 16 ≤ 124`, and `g (2^a * p) ≤ g (2^(m-1))` -/

private lemma g_two_pow_mono {k m : ℕ} (hkm : k ≤ m) : g (2 ^ k) ≤ g (2 ^ m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : g (2 ^ (k + d)) ≤ g (2 * 2 ^ (k + d)) :=
      OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (k + d))
    rw [show 2 * 2 ^ (k + d) = 2 ^ (k + (d + 1)) by rw [← pow_succ', Nat.add_assoc]] at hstep
    exact (ih (by omega)).trans hstep

private def inv16 (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Bool × ℕ × ℕ :=
  (decide (∀ x y : G, x * y = y * x),
   (Finset.univ.filter (fun x : G => x * x = 1)).card,
   (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card)

private lemma inv16_congr {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : G ≃* H) :
    inv16 G = inv16 H := by
  have hab : (∀ x y : G, x * y = y * x) ↔ (∀ x y : H, x * y = y * x) := by
    constructor
    · intro h x y; simpa [map_mul] using congrArg e (h (e.symm x) (e.symm y))
    · intro h x y; exact e.injective (by simpa [map_mul] using h (e x) (e y))
  have h2 : (Finset.univ.filter (fun x : G => x * x = 1)).card =
      (Finset.univ.filter (fun x : H => x * x = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_mul, hx, map_one]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_mul, hy], e.apply_symm_apply y⟩
  have h4 : (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card =
      (Finset.univ.filter (fun x : H => x ^ 4 = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_pow, hx, map_one]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_pow, hy], e.apply_symm_apply y⟩
  simp only [inv16, h2, h4, Prod.mk.injEq, and_true]
  exact decide_eq_decide.mpr hab

private lemma eight_le_g_16 : 8 ≤ g 16 := by
  let G0 := Multiplicative (ZMod 16)
  let G1 := Multiplicative (ZMod 8 × ZMod 2)
  let G2 := Multiplicative (ZMod 4 × ZMod 4)
  let G3 := Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)
  let G4 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  let G5 := DihedralGroup 8
  let G6 := DihedralGroup 4 × Multiplicative (ZMod 2)
  let G7 := QuaternionGroup 2 × Multiplicative (ZMod 2)
  let fam : Fin 8 → FiniteGrp.{0}
    | 0 => FiniteGrp.of G0 | 1 => FiniteGrp.of G1 | 2 => FiniteGrp.of G2 | 3 => FiniteGrp.of G3
    | 4 => FiniteGrp.of G4 | 5 => FiniteGrp.of G5 | 6 => FiniteGrp.of G6 | 7 => FiniteGrp.of G7
  let iv : Fin 8 → Bool × ℕ × ℕ
    | 0 => inv16 G0 | 1 => inv16 G1 | 2 => inv16 G2 | 3 => inv16 G3
    | 4 => inv16 G4 | 5 => inv16 G5 | 6 => inv16 G6 | 7 => inv16 G7
  have hord : ∀ i : Fin 8, Nat.card (fam i) = 16 := by
    intro i; fin_cases i
    · change Nat.card G0 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G1 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G2 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G3 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G4 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G5 = 16; rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    · change Nat.card G6 = 16; rw [Nat.card_prod, Nat.card_eq_fintype_card, DihedralGroup.card, Nat.card_eq_fintype_card]; decide
    · change Nat.card G7 = 16; rw [Nat.card_prod, Nat.card_eq_fintype_card, QuaternionGroup.card, Nat.card_eq_fintype_card]; decide
  have hvals : ∀ i j : Fin 8, iv i = iv j → i = j := by decide
  have hinj : Function.Injective (fun i : Fin 8 =>
      (⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (fam i), fam i, hord i, rfl⟩ : classes 16)) := by
    intro i j hij
    obtain ⟨iso⟩ := Quotient.exact (congrArg Subtype.val hij)
    obtain ⟨e⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso
    apply hvals
    fin_cases i <;> fin_cases j <;> exact inv16_congr e
  let : Finite (classes 16) := (classes_finite 16).to_subtype
  calc (8 : ℕ) = Nat.card (Fin 8) := by simp
    _ ≤ Nat.card (classes 16) := Nat.card_le_card_of_injective _ hinj
    _ = g 16 := Nat.card_coe_set_eq _

private lemma g_8_le_5 : g 8 ≤ 5 := by
  let fam : Fin 5 → FiniteGrp.{0}
    | 0 => FiniteGrp.of (Multiplicative (ZMod 8))
    | 1 => FiniteGrp.of (Multiplicative (ZMod 4 × ZMod 2))
    | 2 => FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))
    | 3 => FiniteGrp.of (DihGrp 4)
    | 4 => FiniteGrp.of Q8Grp
  have h := g_le_of_surj fam fun G hG => by
    rcases classify_order_8 G hG with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  simpa using h

/-- Every finite 2-group of order `2^(k+1)` has a normal subgroup of index 2. -/
private lemma exists_index_two_two_group :
    ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = 2 ^ (k + 1) →
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hG
    refine ⟨⊥, Subgroup.normal_bot, by simp⟩
  | succ k ih =>
    intro G _ _ hG
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpg : IsPGroup 2 G := IsPGroup.of_card hG
    have hnt : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, hG]
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hznt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
    have hzc_gt : 1 < Nat.card (Subgroup.center G) :=
      Finite.one_lt_card_iff_nontrivial.mpr hznt
    have hz_dvd : 2 ∣ Nat.card (Subgroup.center G) := by
      have hd : Nat.card (Subgroup.center G) ∣ 2 ^ (k + 2) :=
        hG ▸ Subgroup.card_subgroup_dvd_card _
      rw [Nat.dvd_prime_pow Nat.prime_two] at hd
      obtain ⟨j, _, hj⟩ := hd
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0; rw [pow_zero] at hj; omega
      rw [hj]; exact dvd_pow_self 2 (by omega)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) 2 hz_dvd
    let K : Subgroup G := Subgroup.zpowers z.1
    have hKN : K.Normal := by
      constructor
      intro x hx g
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hc : Commute g z.1 := Subgroup.mem_center_iff.mp z.2 g
      rw [show g * z.1 ^ n * g⁻¹ = z.1 ^ n by
        rw [(hc.zpow_right n).eq]; group]
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩
    have hKcard : Nat.card K = 2 := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe z, hz]
    have hQcard : Nat.card (G ⧸ K) = 2 ^ (k + 1) := by
      have hm := Subgroup.index_mul_card K
      rw [Subgroup.index_eq_card, hKcard, hG, pow_succ] at hm
      exact Nat.eq_of_mul_eq_mul_right (by decide) hm
    obtain ⟨N', hN'N, hN'c⟩ := ih (G ⧸ K) hQcard
    let N : Subgroup G := N'.comap (QuotientGroup.mk' K)
    have hNN : N.Normal := hN'N.comap (QuotientGroup.mk' K)
    have hidx : N.index = 2 := by
      have hidx' : N'.index = 2 := by
        have hm := Subgroup.index_mul_card N'
        rw [hN'c, hQcard, pow_succ] at hm
        have hm' : N'.index * 2 ^ k = 2 * 2 ^ k := by linarith
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) hm'
      rw [← hidx']
      exact Subgroup.index_comap_of_surjective N' (QuotientGroup.mk'_surjective K)
    have hNc : Nat.card N = 2 ^ (k + 1) := by
      have hm := Subgroup.index_mul_card N
      rw [hidx, hG, pow_succ'] at hm
      exact Nat.eq_of_mul_eq_mul_left (by decide) hm
    exact ⟨N, hNN, hNc⟩

/-- Cocycle data for a `C_2`-extension of `N`: `(α, z)` with `α z = z` and `α² = conj z`. -/
private abbrev Ext2Data (N : Type) [Group N] :=
  {p : MulAut N × N // p.1 p.2 = p.2 ∧ ∀ n : N, p.1 (p.1 n) = p.2 * n * p.2⁻¹}

private structure Ext2 {N : Type} [Group N] (d : Ext2Data N) where
  fst : N
  snd : Bool

private lemma Ext2.ext {N : Type} [Group N] {d : Ext2Data N} {x y : Ext2 d}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private instance {N : Type} [Group N] (d : Ext2Data N) : Group (Ext2 d) where
  mul x y :=
    match x.snd, y.snd with
    | false, s => ⟨x.fst * y.fst, s⟩
    | true, false => ⟨x.fst * d.1.1 y.fst, true⟩
    | true, true => ⟨x.fst * d.1.1 y.fst * d.1.2, false⟩
  one := ⟨1, false⟩
  inv x :=
    match x.snd with
    | false => ⟨x.fst⁻¹, false⟩
    | true => ⟨d.1.2⁻¹ * (d.1.1 x.fst)⁻¹, true⟩
  mul_assoc x y z := by
    rcases x with ⟨a, sx⟩; rcases y with ⟨b, sy⟩; rcases z with ⟨c, sz⟩
    have hαz := d.2.1
    have hα2 := d.2.2
    cases sx <;> cases sy <;> cases sz <;> apply Ext2.ext
    · change (a * b) * c = a * (b * c); group
    · rfl
    · change (a * b) * c = a * (b * c); group
    · rfl
    · change (a * b) * d.1.1 c = a * (b * d.1.1 c); group
    · rfl
    · change (a * b) * d.1.1 c * d.1.2 = a * (b * d.1.1 c * d.1.2); group
    · rfl
    · change (a * d.1.1 b) * d.1.1 c = a * d.1.1 (b * c); simp [map_mul, mul_assoc]
    · rfl
    · change (a * d.1.1 b) * d.1.1 c * d.1.2 = a * d.1.1 (b * c) * d.1.2; simp [map_mul, mul_assoc]
    · rfl
    · change (a * d.1.1 b * d.1.2) * c = a * d.1.1 (b * d.1.1 c) * d.1.2; simp [map_mul, hα2, mul_assoc]
    · rfl
    · change (a * d.1.1 b * d.1.2) * c = a * d.1.1 (b * d.1.1 c * d.1.2); simp only [map_mul, hα2, hαz]; group
    · rfl
  one_mul x := by
    rcases x with ⟨a, sx⟩; cases sx <;> apply Ext2.ext
    · change 1 * a = a; simp
    · rfl
    · change 1 * a = a; simp
    · rfl
  mul_one x := by
    rcases x with ⟨a, sx⟩; cases sx <;> apply Ext2.ext
    · change a * 1 = a; simp
    · rfl
    · change a * d.1.1 1 = a; simp
    · rfl
  inv_mul_cancel x := by
    rcases x with ⟨a, sx⟩
    have hαz := d.2.1
    cases sx <;> apply Ext2.ext
    · change a⁻¹ * a = 1; simp
    · rfl
    · change d.1.2⁻¹ * (d.1.1 a)⁻¹ * d.1.1 a * d.1.2 = 1; group
    · rfl

private instance {N : Type} [Group N] [Finite N] (d : Ext2Data N) : Finite (Ext2 d) :=
  Finite.of_equiv (N × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun x => (x.fst, x.snd),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private def ext2DataMap {N M : Type} [Group N] [Group M] (ψ : N ≃* M) (d : Ext2Data N) :
    Ext2Data M :=
  ⟨((ψ.symm.trans d.1.1).trans ψ, ψ d.1.2), by
    refine ⟨?_, ?_⟩
    · simp [d.2.1]
    · intro m
      have h := congrArg ψ (d.2.2 (ψ.symm m))
      simpa [map_mul, map_inv] using h⟩

private def ext2Congr {N M : Type} [Group N] [Group M] (ψ : N ≃* M) (d : Ext2Data N) :
    Ext2 d ≃* Ext2 (ext2DataMap ψ d) where
  toFun x := ⟨ψ x.fst, x.snd⟩
  invFun y := ⟨ψ.symm y.fst, y.snd⟩
  left_inv x := by cases x; simp
  right_inv y := by cases y; simp
  map_mul' x y := by
    rcases x with ⟨a, sx⟩; rcases y with ⟨b, sy⟩
    cases sx <;> cases sy <;> apply Ext2.ext
    · change ψ (a * b) = ψ a * ψ b; exact map_mul ψ a b
    · rfl
    · change ψ (a * b) = ψ a * ψ b; exact map_mul ψ a b
    · rfl
    · change ψ (a * d.1.1 b) = ψ a * ψ (d.1.1 (ψ.symm (ψ b))); simp [map_mul]
    · rfl
    · change ψ (a * d.1.1 b * d.1.2) = ψ a * ψ (d.1.1 (ψ.symm (ψ b))) * ψ d.1.2; simp [map_mul]
    · rfl

private lemma exists_ext2_of_index_two {G : Type} [Group G] [Finite G]
    (N : Subgroup G) (hNN : N.Normal) (hidx : N.index = 2) :
    ∃ d : Ext2Data N, Nonempty (G ≃* Ext2 d) := by
  classical
  have hne_top : N ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; omega
  have ht_ex : ∃ t : G, t ∉ N := by
    by_contra! hall; exact hne_top (by ext x; simp [hall x])
  obtain ⟨t, ht⟩ := ht_ex
  have hQcard : Nat.card (G ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hidx]
  have ht2 : t * t ∈ N := by
    have hq : (QuotientGroup.mk (s := N) t) ^ 2 = 1 := by
      have hd : orderOf (QuotientGroup.mk (s := N) t) ∣ 2 := hQcard ▸ orderOf_dvd_natCard _
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    rw [sq, ← QuotientGroup.mk_mul] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq
  let z : N := ⟨t * t, ht2⟩
  let α : MulAut N :=
    { toFun := fun n => ⟨t * n.1 * t⁻¹, hNN.conj_mem n.1 n.2 t⟩
      invFun := fun n => ⟨t⁻¹ * n.1 * t, by simpa [inv_inv] using hNN.conj_mem n.1 n.2 t⁻¹⟩
      left_inv := fun n => Subtype.ext (by group)
      right_inv := fun n => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  let d : Ext2Data N := ⟨(α, z), Subtype.ext (by change t * (t * t) * t⁻¹ = t * t; group),
    fun n => Subtype.ext (by change t * (t * n.1 * t⁻¹) * t⁻¹ = (t * t) * n.1 * (t * t)⁻¹; group)⟩
  let toG : Ext2 d →* G :=
    { toFun := fun x => if x.snd then x.fst.1 * t else x.fst.1
      map_one' := by change (1 : N).1 = 1; rfl
      map_mul' := fun x y => by
        rcases x with ⟨a, sx⟩; rcases y with ⟨b, sy⟩
        cases sx <;> cases sy
        · change (a * b).1 = a.1 * b.1; rfl
        · change (a * b).1 * t = a.1 * (b.1 * t); rw [Subgroup.coe_mul, mul_assoc]
        · change a.1 * (t * b.1 * t⁻¹) * t = a.1 * t * b.1; group
        · change a.1 * (t * b.1 * t⁻¹) * (t * t) = a.1 * t * (b.1 * t); group }
  have hinj : Function.Injective toG := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨a, sx⟩ hx
    rw [MonoidHom.mem_ker] at hx
    cases sx
    · dsimp [toG] at hx
      exact Ext2.ext (Subtype.ext hx) rfl
    · dsimp [toG] at hx
      have : t = a.1⁻¹ := eq_inv_of_mul_eq_one_right hx
      exact absurd (this ▸ N.inv_mem a.2) ht
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Ext2 d) := Fintype.ofFinite _
  have hbij : Function.Bijective toG :=
    (Fintype.bijective_iff_injective_and_card toG).mpr
      ⟨hinj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        have he : Ext2 d ≃ N × Bool :=
          { toFun := fun x => (x.fst, x.snd), invFun := fun p => ⟨p.1, p.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr he, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
            mul_comm, ← hidx, Subgroup.index_mul_card]⟩
  exact ⟨d, ⟨(MulEquiv.ofBijective toG hbij).symm⟩⟩

private lemma card_ext2_le_aut_mul_center (N : Type) [Group N] [Fintype N] [DecidableEq N] :
    Nat.card (Ext2Data N) ≤
      Nat.card (MulAut N) * Fintype.card {x : N // ∀ y : N, x * y = y * x} := by
  classical
  let Z := {x : N // ∀ y : N, x * y = y * x}
  let fiber (α : MulAut N) := {z : N // α z = z ∧ ∀ n : N, α (α n) = z * n * z⁻¹}
  have hfib (α : MulAut N) : Nat.card (fiber α) ≤ Fintype.card Z := by
    by_cases hne : Nonempty (fiber α)
    · obtain ⟨z0⟩ := hne
      let toZ : fiber α → Z := fun z => ⟨z0.1⁻¹ * z.1, fun y => by
        have h0 := z0.2.2 y
        have h1 := z.2.2 y
        have heq : z0.1 * y * z0.1⁻¹ = z.1 * y * z.1⁻¹ := h0.symm.trans h1
        calc z0.1⁻¹ * z.1 * y = z0.1⁻¹ * (z.1 * y * z.1⁻¹) * z.1 := by group
          _ = z0.1⁻¹ * (z0.1 * y * z0.1⁻¹) * z.1 := by rw [← heq]
          _ = y * (z0.1⁻¹ * z.1) := by group⟩
      have hinj : Function.Injective toZ := fun a b h =>
        Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective toZ hinj
    · haveI : IsEmpty (fiber α) := not_nonempty_iff.mp hne
      simp
  let e : Ext2Data N ≃ (α : MulAut N) × fiber α :=
    { toFun := fun ⟨⟨α, z⟩, h⟩ => ⟨α, ⟨z, h⟩⟩
      invFun := fun ⟨α, ⟨z, h⟩⟩ => ⟨⟨α, z⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let : Fintype (MulAut N) := Fintype.ofFinite _
  calc Nat.card (Ext2Data N) = Nat.card ((α : MulAut N) × fiber α) := Nat.card_congr e
    _ = ∑ α : MulAut N, Nat.card (fiber α) := Nat.card_sigma
    _ ≤ ∑ _α : MulAut N, Fintype.card Z := Finset.sum_le_sum fun α _ => hfib α
    _ = Nat.card (MulAut N) * Fintype.card Z := by simp [Nat.card_eq_fintype_card]

private lemma card_ext2_c8 : Nat.card (Ext2Data (Multiplicative (ZMod 8))) ≤ 16 := by
  let S := {p : (ZMod 8)ˣ × ZMod 8 // (p.1 : ZMod 8) * p.2 = p.2}
  let toS (d : Ext2Data (Multiplicative (ZMod 8))) : S :=
    let c : ZMod 8 := Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd 1))
    let ci : ZMod 8 := Multiplicative.toAdd (d.1.1.symm (Multiplicative.ofAdd 1))
    have hmul (α : MulAut (Multiplicative (ZMod 8))) (x : ZMod 8) :
        Multiplicative.toAdd (α (Multiplicative.ofAdd x)) =
          Multiplicative.toAdd (α (Multiplicative.ofAdd 1)) * x := by
      have hx : Multiplicative.ofAdd x = Multiplicative.ofAdd (1 : ZMod 8) ^ x.val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    let u : (ZMod 8)ˣ :=
      { val := c, inv := ci,
        val_inv := by
          have := hmul d.1.1 ci
          dsimp only [c, ci] at this ⊢
          rw [ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd] at this
          exact this.symm
        inv_val := by
          have := hmul d.1.1.symm c
          dsimp only [c, ci] at this ⊢
          rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd] at this
          exact this.symm }
    ⟨(u, Multiplicative.toAdd d.1.2), by
      have h := congrArg Multiplicative.toAdd d.2.1
      have hm := hmul d.1.1 (Multiplicative.toAdd d.1.2)
      rw [ofAdd_toAdd] at hm
      exact hm.symm.trans h⟩
  have hinj : Function.Injective toS := by
    intro d1 d2 h
    have hc : d1.1.1 (Multiplicative.ofAdd 1) = d2.1.1 (Multiplicative.ofAdd 1) :=
      Multiplicative.toAdd.injective (congrArg (fun q : S => (q.1.1 : ZMod 8)) h)
    have hz : d1.1.2 = d2.1.2 :=
      Multiplicative.toAdd.injective (congrArg (fun q : S => q.1.2) h)
    apply Subtype.ext; apply Prod.ext
    · apply MulEquiv.ext; intro x
      have hx : x = Multiplicative.ofAdd (1 : ZMod 8) ^ (Multiplicative.toAdd x).val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      rw [hx, map_pow, map_pow, hc]
    · exact hz
  calc Nat.card _ ≤ Nat.card S := Nat.card_le_card_of_injective toS hinj
    _ = Fintype.card S := Nat.card_eq_fintype_card
    _ = 16 := by decide

private lemma zmod4_3_ne_1 : (3 : ZMod 4) ≠ 1 := by decide
private lemma zmod4_2_ne_0 : (2 : ZMod 4) ≠ 0 := by decide
private lemma zmod2_self_add (c : ZMod 2) : c + c = 0 := by revert c; decide
private lemma zmod2_11_h1 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod4x2_d00 : ((0 : ZMod 4), (0 : ZMod 2)) + (0, 0) = 0 := by decide
private lemma zmod4x2_d01 : ((0 : ZMod 4), (1 : ZMod 2)) + (0, 1) = 0 := by decide
private lemma zmod4x2_d20 : ((2 : ZMod 4), (0 : ZMod 2)) + (2, 0) = 0 := by decide
private lemma zmod4x2_d21 : ((2 : ZMod 4), (1 : ZMod 2)) + (2, 1) = 0 := by decide

private lemma card_ext2_c4xc2 :
    Nat.card (Ext2Data (Multiplicative (ZMod 4 × ZMod 2))) ≤ 32 := by
  let A := ZMod 4 × ZMod 2
  let GoodAut (p : A × A) : Prop :=
    (p.1.1 = 1 ∨ p.1.1 = 3) ∧ (p.2.1 = 0 ∨ p.2.1 = 2) ∧ p.2.2 = 1
  let evalA (p : A × A) (z : A) : A := z.1.val • p.1 + z.2.val • p.2
  let GoodPair := Bool × ZMod 2 × Bool
  let decPair (g : GoodPair) : A × A :=
    ((if g.1 then 1 else 3, g.2.1), (if g.2.2 then 0 else 2, 1))
  let S := {q : GoodPair × A // evalA (decPair q.1) q.2 = q.2}
  let toS (d : Ext2Data (Multiplicative A)) : S :=
    let e1 : A := (1, 0)
    let e2 : A := (0, 1)
    let v1 : A := Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd e1))
    let v2 : A := Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd e2))
    have hev (z : A) : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd z)) = evalA (v1, v2) z := by
      have hz : Multiplicative.ofAdd z =
          Multiplicative.ofAdd e1 ^ z.1.val * Multiplicative.ofAdd e2 ^ z.2.val := by
        apply Multiplicative.toAdd.injective
        rcases z with ⟨i, j⟩
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> decide
      rw [hz, map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
    have hv1 : v1.1 = 1 ∨ v1.1 = 3 := by
      have hne : d.1.1 (Multiplicative.ofAdd (2, 0)) ≠ 1 := fun h => by
        have := d.1.1.injective (h.trans (map_one _).symm)
        exact absurd (congrArg Multiplicative.toAdd this) (by decide)
      have h2 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (2, 0))) = v1 + v1 := by
        rw [show Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) =
          Multiplicative.ofAdd e1 * Multiplicative.ofAdd e1 from
            Multiplicative.toAdd.injective (by decide), map_mul, toAdd_mul]
      have hvv : v1 + v1 ≠ 0 := fun h => hne (Multiplicative.toAdd.injective (h2.trans h))
      rcases v1 with ⟨i, j⟩
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
      · exact absurd (by decide) hvv
      · exact absurd (by decide) hvv
      · left; rfl
      · left; rfl
      · exact absurd (by decide) hvv
      · exact absurd (by decide) hvv
      · right; rfl
      · right; rfl
    have hv2 : (v2.1 = 0 ∨ v2.1 = 2) ∧ v2.2 = 1 := by
      have h20 : v2 + v2 = 0 := by
        have h : d.1.1 (Multiplicative.ofAdd e2 * Multiplicative.ofAdd e2) = 1 := by
          rw [show Multiplicative.ofAdd e2 * Multiplicative.ofAdd e2 = 1 from
            Multiplicative.toAdd.injective (by decide), map_one]
        simpa [v2, map_mul, toAdd_mul] using congrArg Multiplicative.toAdd h
      have hne0 : v2 ≠ 0 := fun h => by
        have := d.1.1.injective ((Multiplicative.toAdd.injective h).trans (map_one _).symm)
        exact absurd (congrArg Multiplicative.toAdd this) (by decide)
      have hne20 : v2 ≠ (2, 0) := fun h => by
        have hv1_2 : v1 + v1 = (2, 0) := by
          rcases v1 with ⟨i, j⟩
          rcases hv1 with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> decide
        have h12 : d.1.1 (Multiplicative.ofAdd e2) = d.1.1 (Multiplicative.ofAdd (2, 0)) := by
          apply Multiplicative.toAdd.injective
          have h2 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (2, 0))) = v1 + v1 := by
            rw [show Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) =
              Multiplicative.ofAdd e1 * Multiplicative.ofAdd e1 from
                Multiplicative.toAdd.injective (by decide), map_mul, toAdd_mul]
          rw [h2, hv1_2]; exact h
        exact absurd (congrArg Multiplicative.toAdd (d.1.1.injective h12)) (by decide)
      rcases v2 with ⟨i, j⟩
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
      · exact absurd rfl hne0
      · exact ⟨Or.inl rfl, rfl⟩
      · exact absurd h20 (by decide)
      · exact absurd h20 (by decide)
      · exact absurd rfl hne20
      · exact ⟨Or.inr rfl, rfl⟩
      · exact absurd h20 (by decide)
      · exact absurd h20 (by decide)
    let gp : GoodPair := (decide (v1.1 = 1), v1.2, decide (v2.1 = 0))
    have hgp : decPair gp = (v1, v2) := by
      apply Prod.ext
      · apply Prod.ext
        · rcases hv1 with h | h <;> simp [decPair, gp, h, zmod4_3_ne_1]
        · rfl
      · apply Prod.ext
        · rcases hv2.1 with h | h <;> simp [decPair, gp, h, zmod4_2_ne_0]
        · exact hv2.2.symm
    ⟨(gp, Multiplicative.toAdd d.1.2), by
      rw [hgp, ← hev, ofAdd_toAdd, d.2.1]⟩
  have hdec_toS : ∀ d : Ext2Data (Multiplicative A),
      decPair (toS d).1.1 =
        (Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (1, 0))),
         Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (0, 1)))) := by
    intro d
    dsimp only [toS]
    apply Prod.ext
    · apply Prod.ext
      · rcases (show (Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (1, 0)))).1 = 1 ∨
            (Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (1, 0)))).1 = 3 by
            have := (toS d).2; dsimp only [toS] at this
            by_contra h; push Not at h
            rcases h0 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)))) with ⟨i, j⟩
            have hne : d.1.1 (Multiplicative.ofAdd (2, 0)) ≠ 1 := fun he => by
              have := d.1.1.injective (he.trans (map_one _).symm)
              exact absurd (congrArg Multiplicative.toAdd this) (by decide)
            have h2 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (2, 0))) = (i, j) + (i, j) := by
              rw [show Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) =
                Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (1, 0) from
                  Multiplicative.toAdd.injective (by decide), map_mul, toAdd_mul, h0]
            rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
            · exact hne (Multiplicative.toAdd.injective (h2.trans (by decide)))
            · exact hne (Multiplicative.toAdd.injective (h2.trans (by decide)))
            · exact h.1 (by simp [h0])
            · exact h.1 (by simp [h0])
            · exact hne (Multiplicative.toAdd.injective (h2.trans (by decide)))
            · exact hne (Multiplicative.toAdd.injective (h2.trans (by decide)))
            · exact h.2 (by simp [h0])
            · exact h.2 (by simp [h0])) with h | h <;> simp [decPair, h, zmod4_3_ne_1]
      · rfl
    · have h20 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))) +
          Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (0, 1))) = 0 := by
        have h : d.1.1 (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) * Multiplicative.ofAdd (0, 1)) = 1 := by
          rw [show Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) * Multiplicative.ofAdd (0, 1) = 1 from
            Multiplicative.toAdd.injective (by decide), map_one]
        simpa [map_mul, toAdd_mul] using congrArg Multiplicative.toAdd h
      have hne0 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))) ≠ 0 := fun h => by
        exact absurd (congrArg Multiplicative.toAdd (d.1.1.injective ((Multiplicative.toAdd.injective h).trans (map_one _).symm))) (by decide)
      have hne20 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))) ≠ (2, 0) := fun h => by
        have h1 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)))) +
            Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (1, 0))) = (2, 0) := by
          have hne : d.1.1 (Multiplicative.ofAdd (2, 0)) ≠ 1 := fun he =>
            absurd (congrArg Multiplicative.toAdd (d.1.1.injective (he.trans (map_one _).symm))) (by decide)
          have h2 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (2, 0))) =
              Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (1, 0))) +
              Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd (1, 0))) := by
            rw [show Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) =
              Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (1, 0) from
                Multiplicative.toAdd.injective (by decide), map_mul, toAdd_mul]
          rcases h1v : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)))) with ⟨i, j⟩
          rw [h1v] at h2
          rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
          · exact absurd (Multiplicative.toAdd.injective (h2.trans zmod4x2_d00)) hne
          · exact absurd (Multiplicative.toAdd.injective (h2.trans zmod4x2_d01)) hne
          · decide
          · decide
          · exact absurd (Multiplicative.toAdd.injective (h2.trans zmod4x2_d20)) hne
          · exact absurd (Multiplicative.toAdd.injective (h2.trans zmod4x2_d21)) hne
          · decide
          · decide
        have h12 : d.1.1 (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))) = d.1.1 (Multiplicative.ofAdd (2, 0)) := by
          apply Multiplicative.toAdd.injective
          rw [show Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) =
            Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (1, 0) from
              Multiplicative.toAdd.injective (by decide), map_mul, toAdd_mul, h1, h]
        exact absurd (congrArg Multiplicative.toAdd (d.1.1.injective h12)) (by decide)
      rcases h0 : Multiplicative.toAdd (d.1.1 (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))) with ⟨i, j⟩
      rw [h0] at h20 hne0 hne20
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
      · exact absurd rfl hne0
      · simp [decPair]
      · exact absurd h20 (by decide)
      · exact absurd h20 (by decide)
      · exact absurd rfl hne20
      · simp [decPair, zmod4_2_ne_0]
      · exact absurd h20 (by decide)
      · exact absurd h20 (by decide)
  have hinj : Function.Injective toS := by
    intro d1 d2 h
    have hp := (hdec_toS d1).symm.trans ((congrArg (fun q : S => decPair q.1.1) h).trans (hdec_toS d2))
    have h1 : d1.1.1 (Multiplicative.ofAdd (1, 0)) = d2.1.1 (Multiplicative.ofAdd (1, 0)) :=
      Multiplicative.toAdd.injective (congrArg Prod.fst hp)
    have h2 : d1.1.1 (Multiplicative.ofAdd (0, 1)) = d2.1.1 (Multiplicative.ofAdd (0, 1)) :=
      Multiplicative.toAdd.injective (congrArg Prod.snd hp)
    have hz : d1.1.2 = d2.1.2 :=
      Multiplicative.toAdd.injective (congrArg (fun q : S => q.1.2) h)
    apply Subtype.ext; apply Prod.ext
    · apply MulEquiv.ext; intro x
      rcases hx : Multiplicative.toAdd x with ⟨i, j⟩
      have hxeq : x = Multiplicative.ofAdd (1, 0) ^ i.val * Multiplicative.ofAdd (0, 1) ^ j.val := by
        apply Multiplicative.toAdd.injective; rw [hx]
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> decide
      rw [hxeq, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2]
    · exact hz
  calc Nat.card _ ≤ Nat.card S := Nat.card_le_card_of_injective toS hinj
    _ = Fintype.card S := Nat.card_eq_fintype_card
    _ = 32 := by decide

private lemma dih4_r0_sq_ne : (⟨1, 0⟩ : DihGrp 4) * ⟨1, 0⟩ ≠ 1 := by decide
private lemma dih4_s0_sq : (⟨0, 1⟩ : DihGrp 4) * ⟨0, 1⟩ = 1 := by decide
private lemma dih4_s0_ne1 : (⟨0, 1⟩ : DihGrp 4) ≠ 1 := by decide
private lemma dih4_s0_ne_r2 : (⟨0, 1⟩ : DihGrp 4) ≠ (⟨1, 0⟩ : DihGrp 4) * ⟨1, 0⟩ := by decide
private lemma q8_r0_sq_ne : (⟨1, 0⟩ : Q8Grp) * ⟨1, 0⟩ ≠ 1 := by decide
private lemma q8_s0_sq_ne : (⟨0, 1⟩ : Q8Grp) * ⟨0, 1⟩ ≠ 1 := by decide
private lemma q8_s0_ne_r0 : (⟨0, 1⟩ : Q8Grp) ≠ ⟨1, 0⟩ := by decide
private lemma q8_s0_ne_r0inv : (⟨0, 1⟩ : Q8Grp) ≠ (⟨1, 0⟩ : Q8Grp)⁻¹ := by decide

private lemma card_ext2_dih4 : Nat.card (Ext2Data (DihGrp 4)) ≤ 16 := by
  let r0 : DihGrp 4 := ⟨1, 0⟩
  let s0 : DihGrp 4 := ⟨0, 1⟩
  let A := {u : DihGrp 4 // u * u ≠ 1} × {v : DihGrp 4 // v * v = 1 ∧ v ≠ 1 ∧ v ≠ ⟨2, 0⟩}
  let toA (α : MulAut (DihGrp 4)) : A :=
    (⟨α r0, fun h => by
        have h1 : α (r0 * r0) = α 1 := by rw [map_mul, h, map_one]
        exact dih4_r0_sq_ne (α.injective h1)⟩,
     ⟨α s0, by
        refine ⟨by rw [← map_mul, dih4_s0_sq, map_one],
                fun h => dih4_s0_ne1 (α.injective (h.trans (map_one α).symm)),
                fun h => ?_⟩
        have hr2 : α r0 * α r0 = ⟨2, 0⟩ := by
          have hall : ∀ u : DihGrp 4, u * u ≠ 1 → u * u = ⟨2, 0⟩ := by decide
          exact hall (α r0) (fun h0 => by
            have h1 : α (r0 * r0) = α 1 := by rw [map_mul, h0, map_one]
            exact dih4_r0_sq_ne (α.injective h1))
        exact dih4_s0_ne_r2 (α.injective (by rw [map_mul, hr2, h]))⟩)
  have hinj : Function.Injective toA := by
    intro α β h
    have hr : α r0 = β r0 := congrArg (fun p => p.1.1) h
    have hs : α s0 = β s0 := congrArg (fun p => p.2.1) h
    apply MulEquiv.ext; intro x
    rcases x with ⟨a, b⟩
    have hx : (⟨a, b⟩ : DihGrp 4) = r0 ^ a.val * s0 ^ b.val := by
      rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
    rw [hx, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hr, hs]
  have haut : Nat.card (MulAut (DihGrp 4)) ≤ 8 := by
    calc Nat.card _ ≤ Nat.card A := Nat.card_le_card_of_injective toA hinj
      _ = Fintype.card A := Nat.card_eq_fintype_card
      _ = 8 := by decide
  have hz : Fintype.card {x : DihGrp 4 // ∀ y : DihGrp 4, x * y = y * x} = 2 := by decide
  calc Nat.card (Ext2Data (DihGrp 4))
      ≤ Nat.card (MulAut (DihGrp 4)) * Fintype.card {x : DihGrp 4 // ∀ y, x * y = y * x} :=
          card_ext2_le_aut_mul_center (DihGrp 4)
    _ ≤ 8 * 2 := by rw [hz]; exact Nat.mul_le_mul_right 2 haut

private lemma card_ext2_q8 : Nat.card (Ext2Data Q8Grp) ≤ 48 := by
  let r0 : Q8Grp := ⟨1, 0⟩
  let s0 : Q8Grp := ⟨0, 1⟩
  let A := {p : Q8Grp × Q8Grp // p.1 * p.1 ≠ 1 ∧ p.2 * p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1⁻¹}
  let toA (α : MulAut Q8Grp) : A :=
    ⟨(α r0, α s0),
      fun h => by
        have h1 : α (r0 * r0) = α 1 := by rw [map_mul, h, map_one]
        exact q8_r0_sq_ne (α.injective h1),
      fun h => by
        have h1 : α (s0 * s0) = α 1 := by rw [map_mul, h, map_one]
        exact q8_s0_sq_ne (α.injective h1),
      fun h => q8_s0_ne_r0 (α.injective h),
      fun h => q8_s0_ne_r0inv (α.injective (h.trans (map_inv α r0).symm))⟩
  have hinj : Function.Injective toA := by
    intro α β h
    have hr : α r0 = β r0 := congrArg (fun p => p.1.1) h
    have hs : α s0 = β s0 := congrArg (fun p => p.1.2) h
    apply MulEquiv.ext; intro x
    rcases x with ⟨a, b⟩
    have hx : (⟨a, b⟩ : Q8Grp) = r0 ^ a.val * s0 ^ b.val := by
      rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
    rw [hx, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hr, hs]
  have haut : Nat.card (MulAut Q8Grp) ≤ 24 := by
    calc Nat.card _ ≤ Nat.card A := Nat.card_le_card_of_injective toA hinj
      _ = Fintype.card A := Nat.card_eq_fintype_card
      _ = 24 := by decide
  have hz : Fintype.card {x : Q8Grp // ∀ y : Q8Grp, x * y = y * x} = 2 := by decide
  calc Nat.card (Ext2Data Q8Grp)
      ≤ Nat.card (MulAut Q8Grp) * Fintype.card {x : Q8Grp // ∀ y, x * y = y * x} :=
          card_ext2_le_aut_mul_center Q8Grp
    _ ≤ 24 * 2 := by rw [hz]; exact Nat.mul_le_mul_right 2 haut

private abbrev V3 := ZMod 2 × ZMod 2 × ZMod 2
private abbrev P2C := Multiplicative V3

private def transvAut : MulAut P2C where
  toFun x := let v := Multiplicative.toAdd x; Multiplicative.ofAdd (v.1 + v.2.2, v.2.1, v.2.2)
  invFun x := let v := Multiplicative.toAdd x; Multiplicative.ofAdd (v.1 + v.2.2, v.2.1, v.2.2)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    dsimp only []
    simp only [toAdd_ofAdd]
    rcases Multiplicative.toAdd x with ⟨a, b, c⟩
    exact Prod.ext (by rw [add_assoc, zmod2_self_add, add_zero]) rfl
  right_inv x := by
    apply Multiplicative.toAdd.injective
    dsimp only []
    simp only [toAdd_ofAdd]
    rcases Multiplicative.toAdd x with ⟨a, b, c⟩
    exact Prod.ext (by rw [add_assoc, zmod2_self_add, add_zero]) rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    rcases Multiplicative.toAdd x with ⟨a, b, c⟩
    rcases Multiplicative.toAdd y with ⟨a', b', c'⟩
    ext <;> dsimp <;> ring

private lemma p2c_involution_conj (α : MulAut P2C) (hα2 : ∀ x, α (α x) = x) (hne : α ≠ 1) :
    ∃ β : MulAut P2C, (β.symm.trans α).trans β = transvAut := by
  classical
  have h2z : ∀ v : V3, v + v = 0 := fun ⟨a, b, c⟩ =>
    Prod.ext (zmod2_self_add a) (Prod.ext (zmod2_self_add b) (zmod2_self_add c))
  let T : V3 →+ V3 :=
    { toFun := fun v => Multiplicative.toAdd (α (Multiplicative.ofAdd v))
      map_zero' := by change Multiplicative.toAdd (α 1) = 0; simp
      map_add' := fun u w => by simp [ofAdd_add, map_mul, toAdd_mul] }
  have hT2 (v : V3) : T (T v) = v := by
    simpa [T] using congrArg Multiplicative.toAdd (hα2 (Multiplicative.ofAdd v))
  let D : V3 →+ V3 :=
    { toFun := fun v => v + T v
      map_zero' := by simp
      map_add' := fun u w => by simp only [map_add]; abel }
  have hD2 (v : V3) : D (D v) = 0 := by
    change (v + T v) + T (v + T v) = 0
    rw [map_add, hT2 v, show (v + T v) + (T v + v) = (v + v) + (T v + T v) by abel, h2z, h2z, add_zero]
  have hv3_ex : ∃ v3 : V3, D v3 ≠ 0 := by
    by_contra! hall
    apply hne; apply MulEquiv.ext; intro x
    have h := hall (Multiplicative.toAdd x)
    apply Multiplicative.toAdd.injective
    have : T (Multiplicative.toAdd x) = Multiplicative.toAdd x := by
      calc T (Multiplicative.toAdd x) = (Multiplicative.toAdd x + Multiplicative.toAdd x) + T (Multiplicative.toAdd x) := by rw [h2z, zero_add]
        _ = Multiplicative.toAdd x + (Multiplicative.toAdd x + T (Multiplicative.toAdd x)) := add_assoc _ _ _
        _ = Multiplicative.toAdd x + D (Multiplicative.toAdd x) := rfl
        _ = Multiplicative.toAdd x := by rw [h, add_zero]
    simpa [T] using this
  obtain ⟨v3, hv3⟩ := hv3_ex
  let v1 : V3 := D v3
  have hv1_ne : v1 ≠ 0 := hv3
  have hv1_ker : v1 ∈ D.ker := hD2 v3
  -- |D.ker| ≥ 3 since D.range ≤ D.ker and |D.range| * |D.ker| = 8
  have hker_ge : 3 ≤ Nat.card D.ker := by
    have hle : D.range ≤ D.ker := by
      rintro _ ⟨v, rfl⟩; exact hD2 v
    have hcr : Nat.card D.range ≤ Nat.card D.ker :=
      Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hle)
    have hprod : Nat.card D.range * Nat.card D.ker = 8 := by
      have e := QuotientAddGroup.quotientKerEquivRange D
      have hi := AddSubgroup.index_mul_card D.ker
      rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv] at hi
      rw [hi, Nat.card_eq_fintype_card]; decide
    nlinarith
  have hv2_ex : ∃ v2 : V3, v2 ∈ D.ker ∧ v2 ≠ 0 ∧ v2 ≠ v1 := by
    by_contra! hall
    have hsub : (Finset.univ.filter fun v : V3 => v ∈ D.ker) ⊆ {0, v1} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : v = 0; · exact Or.inl h0
      · exact Or.inr (hall v hv h0)
    have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hck : (Finset.univ.filter fun v : V3 => v ∈ D.ker).card = Nat.card D.ker := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    omega
  obtain ⟨v2, hv2_ker, hv2_ne0, hv2_ne1⟩ := hv2_ex
  have hT_fix {v : V3} (hv : v ∈ D.ker) : T v = v := by
    have h : v + T v = 0 := hv
    calc T v = (v + v) + T v := by rw [h2z, zero_add]
      _ = v + (v + T v) := add_assoc _ _ _
      _ = v := by rw [h, add_zero]
  let lin (x : V3) : V3 :=
    (if x.1 = 0 then 0 else v1) + (if x.2.1 = 0 then 0 else v2) + (if x.2.2 = 0 then 0 else v3)
  have hlin_add (x y : V3) : lin (x + y) = lin x + lin y := by
    have hbit : ∀ (a b : ZMod 2) (v : V3),
        (if a + b = 0 then (0 : V3) else v) = (if a = 0 then 0 else v) + (if b = 0 then 0 else v) := by
      intro a b v
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [h2z, zmod2_11_h1]
    simp only [lin, Prod.fst_add, Prod.snd_add, hbit]; abel
  have hlin_zero : ∀ z : V3, lin z = 0 → z = 0 := by
    rintro ⟨a, b, c⟩ hz
    have hsum_ne (u w : V3) (huw : u ≠ w) : u + w ≠ 0 := fun h0 => huw (by
      calc u = u + 0 := (add_zero u).symm
        _ = u + (u + w) := by rw [h0]
        _ = (u + u) + w := (add_assoc _ _ _).symm
        _ = w := by rw [h2z, zero_add])
    have hv3_not (w : V3) (hw : w ∈ D.ker) : w ≠ v3 := fun h => hv3 (h ▸ hw)
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;> simp [lin] at hz
    · rfl
    · exact absurd hz (hv3_not 0 D.ker.zero_mem).symm
    · exact absurd hz hv2_ne0
    · exact absurd hz (hsum_ne v2 v3 (hv3_not v2 hv2_ker))
    · exact absurd hz hv1_ne
    · exact absurd hz (hsum_ne v1 v3 (hv3_not v1 hv1_ker))
    · exact absurd hz (hsum_ne v1 v2 hv2_ne1.symm)
    · exact absurd hz (hsum_ne (v1 + v2) v3 (hv3_not (v1 + v2) (D.ker.add_mem hv1_ker hv2_ker)))
  let mh : P2C →* P2C :=
    { toFun := fun x => Multiplicative.ofAdd (lin (Multiplicative.toAdd x))
      map_one' := by change Multiplicative.ofAdd (lin 0) = 1; simp [lin]
      map_mul' := fun x y => by simp [toAdd_mul, hlin_add, ofAdd_add] }
  have hmh_inj : Function.Injective mh := fun x y hxy => by
    apply Multiplicative.toAdd.injective
    have h0 : lin (Multiplicative.toAdd x + Multiplicative.toAdd y) = 0 := by
      rw [hlin_add, Multiplicative.ofAdd.injective hxy, h2z]
    have hxy0 := hlin_zero _ h0
    calc Multiplicative.toAdd x = Multiplicative.toAdd x + (Multiplicative.toAdd y + Multiplicative.toAdd y) := by rw [h2z, add_zero]
      _ = (Multiplicative.toAdd x + Multiplicative.toAdd y) + Multiplicative.toAdd y := (add_assoc _ _ _).symm
      _ = Multiplicative.toAdd y := by rw [hxy0, zero_add]
  let γ : MulAut P2C := MulEquiv.ofBijective mh
    ((Fintype.bijective_iff_injective_and_card mh).mpr ⟨hmh_inj, rfl⟩)
  refine ⟨γ.symm, ?_⟩
  apply MulEquiv.ext; intro x
  simp only [MulEquiv.trans_apply, MulEquiv.symm_symm]
  apply γ.injective
  rw [MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  change T (lin (Multiplicative.toAdd x)) = lin (Multiplicative.toAdd (transvAut x))
  have htv : Multiplicative.toAdd (transvAut x) =
      ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2.2,
       (Multiplicative.toAdd x).2.1, (Multiplicative.toAdd x).2.2) := rfl
  rw [htv]
  rcases Multiplicative.toAdd x with ⟨a, b, c⟩
  have hTv3 : T v3 = v1 + v3 := by
    dsimp [v1, D]
    calc T v3 = (v3 + v3) + T v3 := by rw [h2z, zero_add]
      _ = (v3 + T v3) + v3 := by abel
  have h011 : v2 + (v1 + v3) = v1 + v2 + v3 := by
    rw [← add_assoc v2 v1 v3, add_comm v2 v1]
  have h101 : v1 + (v1 + v3) = v3 := by
    rw [← add_assoc v1 v1 v3, h2z v1, zero_add]
  have h111 : v1 + v2 + (v1 + v3) = v2 + v3 := by
    rw [← add_assoc (v1 + v2) v1 v3, add_right_comm v1 v2 v1, h2z v1, zero_add]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
    simp [lin, map_add, hT_fix hv1_ker, hT_fix hv2_ker, hTv3, zmod2_11_h1, h011, h101, h111]

private def ext2Eq {N : Type} [Group N] {d1 d2 : Ext2Data N} (h : d1 = d2) :
    Ext2 d1 ≃* Ext2 d2 := by subst h; exact MulEquiv.refl _

private lemma card_fixT_eq : Fintype.card {z : P2C // transvAut z = z} = 4 := by decide

private lemma g_16_le_124 : g 16 ≤ 124 := by
  classical
  let P0 := Multiplicative (ZMod 8)
  let P1 := Multiplicative (ZMod 4 × ZMod 2)
  let P3 := DihGrp 4
  let P4 := Q8Grp
  let : Finite (MulAut P0) := Finite.of_injective (fun f : MulAut P0 => (f : P0 → P0)) DFunLike.coe_injective
  let : Finite (MulAut P1) := Finite.of_injective (fun f : MulAut P1 => (f : P1 → P1)) DFunLike.coe_injective
  let : Finite (MulAut P3) := Finite.of_injective (fun f : MulAut P3 => (f : P3 → P3)) DFunLike.coe_injective
  let : Finite (MulAut P4) := Finite.of_injective (fun f : MulAut P4 => (f : P4 → P4)) DFunLike.coe_injective
  let FixT := {z : P2C // transvAut z = z}
  let mkId (z : P2C) : Ext2Data P2C := ⟨(1, z), rfl, fun n => by simp⟩
  let mkTr (z : FixT) : Ext2Data P2C :=
    ⟨(transvAut, z.1), z.2, fun n => by
      simp only [mul_comm z.1 n, mul_inv_cancel_right]
      exact transvAut.left_inv n⟩
  let idx := Ext2Data P0 ⊕ Ext2Data P1 ⊕ (P2C ⊕ FixT) ⊕ Ext2Data P3 ⊕ Ext2Data P4
  let f : idx → FiniteGrp.{0}
    | .inl d => FiniteGrp.of (Ext2 d)
    | .inr (.inl d) => FiniteGrp.of (Ext2 d)
    | .inr (.inr (.inl (.inl z))) => FiniteGrp.of (Ext2 (mkId z))
    | .inr (.inr (.inl (.inr z))) => FiniteGrp.of (Ext2 (mkTr z))
    | .inr (.inr (.inr (.inl d))) => FiniteGrp.of (Ext2 d)
    | .inr (.inr (.inr (.inr d))) => FiniteGrp.of (Ext2 d)
  have hle : g 16 ≤ Nat.card idx := by
    refine g_le_of_surj f fun G hG => ?_
    obtain ⟨N, hNN, hNc⟩ := exists_index_two_two_group 3 G (by simpa using hG)
    have hidx : N.index = 2 := by
      have hm := Subgroup.index_mul_card N
      rw [hNc, hG] at hm; omega
    obtain ⟨d, ⟨e⟩⟩ := exists_ext2_of_index_two N hNN hidx
    rcases classify_order_8 N (by simpa using hNc) with h | h | h | h | h
    · obtain ⟨ψ⟩ := h
      exact ⟨.inl (ext2DataMap ψ d), ⟨e.trans (ext2Congr ψ d)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inl (ext2DataMap ψ d)), ⟨e.trans (ext2Congr ψ d)⟩⟩
    · obtain ⟨ψ⟩ := h
      let d' := ext2DataMap ψ d
      by_cases h1 : d'.1.1 = 1
      · have hdeq : d' = mkId d'.1.2 := Subtype.ext (Prod.ext h1 rfl)
        have hdeqE : Ext2 d' ≃* Ext2 (mkId d'.1.2) := by rw [hdeq]
        exact ⟨.inr (.inr (.inl (.inl d'.1.2))),
          ⟨e.trans ((ext2Congr ψ d).trans hdeqE)⟩⟩
      · have hα2 : ∀ x : P2C, d'.1.1 (d'.1.1 x) = x := fun x => by
          simpa [mul_comm] using d'.2.2 x
        obtain ⟨β, hβ⟩ := p2c_involution_conj d'.1.1 hα2 h1
        let d'' := ext2DataMap β d'
        have htr : d''.1.1 = transvAut := hβ
        have hfix : transvAut d''.1.2 = d''.1.2 := htr ▸ d''.2.1
        have hdeq : d'' = mkTr ⟨d''.1.2, hfix⟩ := Subtype.ext (Prod.ext htr rfl)
        have hdeqE : Ext2 d'' ≃* Ext2 (mkTr ⟨d''.1.2, hfix⟩) := ext2Eq hdeq
        exact ⟨.inr (.inr (.inl (.inr ⟨d''.1.2, hfix⟩))),
          ⟨e.trans ((ext2Congr ψ d).trans ((ext2Congr β d').trans hdeqE))⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (ext2DataMap ψ d)))), ⟨e.trans (ext2Congr ψ d)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (ext2DataMap ψ d)))), ⟨e.trans (ext2Congr ψ d)⟩⟩
  have hcP2 : Nat.card P2C = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  have hcFix : Nat.card FixT = 4 := by
    rw [Nat.card_eq_fintype_card]; convert card_fixT_eq
  calc g 16 ≤ Nat.card idx := hle
    _ = Nat.card (Ext2Data P0) + (Nat.card (Ext2Data P1) +
          ((Nat.card P2C + Nat.card FixT) +
            (Nat.card (Ext2Data P3) + Nat.card (Ext2Data P4)))) := by
          simp [idx, Nat.card_sum]
    _ ≤ 16 + (32 + ((8 + 4) + (16 + 48))) := by
          rw [hcP2, hcFix]
          exact Nat.add_le_add card_ext2_c8
            (Nat.add_le_add card_ext2_c4xc2 (Nat.add_le_add le_rfl
              (Nat.add_le_add card_ext2_dih4 card_ext2_q8)))

private lemma two_pow_11_le_g_256 : 2 ^ 11 ≤ g 256 := by
  have h := Erdos1160Growth.SharpFamily.sharp_parameter_lower (d := 5) (s := 3) (by decide)
  norm_num at h
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2 ^ 25)
  calc 2 ^ 11 * 2 ^ 25 = 2 ^ 36 := by decide
    _ ≤ g 256 * 2 ^ 25 := h

private lemma large_prime_a_ge_5 {a p m : ℕ} [hp : Fact p.Prime]
    (hodd : Odd p) (hlt : 2 ^ a < p) (ha5 : 5 ≤ a) (hhi : 2 ^ a * p < 2 ^ m) :
    g (2 ^ a * p) ≤ g (2 ^ (m - 1)) := by
  have h2a_le : 2 * a ≤ m - 1 := by
    have hlt2 : 2 ^ (2 * a) < 2 ^ m := by
      calc 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
        _ < 2 ^ a * p := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos a)
        _ < 2 ^ m := hhi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    omega
  -- g (2^a * p) ≤ 2^a * g (2^a), and g(2^a)^6 * 2^a ≤ 2^(a^3), so (g(2^a*p))^6 ≤ 2^(a^3 + 5*a)
  have hup : g (2 ^ a * p) ^ 6 ≤ 2 ^ (a ^ 3 + 5 * a) := by
    have h1 := Nat.pow_le_pow_left (g_two_pow_mul_prime_le a p hodd hlt) 6
    rw [mul_pow, ← pow_mul] at h1
    have hpc := pc_two_pow a
    calc g (2 ^ a * p) ^ 6 ≤ 2 ^ (a * 6) * g (2 ^ a) ^ 6 := h1
      _ = 2 ^ (5 * a) * (g (2 ^ a) ^ 6 * 2 ^ a) := by
            rw [show a * 6 = 5 * a + a by omega, pow_add]; ring
      _ ≤ 2 ^ (5 * a) * 2 ^ (a ^ 3) := Nat.mul_le_mul_left _ hpc
      _ = 2 ^ (a ^ 3 + 5 * a) := by rw [← pow_add, add_comm]
  have hgoal (d s : ℕ) (hs : s ≤ d) (hds : d + s = 2 * a)
      (hexp : a ^ 3 + 5 * a + 6 * (d * d) ≤ 6 * (s * (d * (d - 1) / 2 + d - s))) :
      g (2 ^ a * p) ≤ g (2 ^ (2 * a)) := by
    have hlow := Nat.pow_le_pow_left (Erdos1160Growth.SharpFamily.sharp_parameter_lower hs) 6
    rw [mul_pow, ← pow_mul, ← pow_mul, hds] at hlow
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (6 * (d * d))) _ (Nat.two_pow_pos _)
    calc g (2 ^ a * p) ^ 6 * 2 ^ (6 * (d * d))
        ≤ 2 ^ (a ^ 3 + 5 * a) * 2 ^ (6 * (d * d)) := Nat.mul_le_mul_right _ hup
      _ = 2 ^ (a ^ 3 + 5 * a + 6 * (d * d)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (6 * (s * (d * (d - 1) / 2 + d - s))) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ (s * (d * (d - 1) / 2 + d - s) * 6) := by rw [mul_comm 6]
      _ ≤ g (2 ^ (2 * a)) ^ 6 * 2 ^ (d * d * 6) := hlow
      _ = g (2 ^ (2 * a)) ^ 6 * 2 ^ (6 * (d * d)) := by rw [mul_comm (d * d) 6]
  have hteven (u : ℕ) : (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hle2a : g (2 ^ a * p) ≤ g (2 ^ (2 * a)) := by
    let k := a / 3
    have hmod : a = 3 * k ∨ a = 3 * k + 1 ∨ a = 3 * k + 2 := by dsimp [k]; omega
    rcases hmod with ha_eq | ha_eq | ha_eq
    · have hk2 : 2 ≤ k := by omega
      apply hgoal (4 * k) (2 * k) (by omega) (by omega)
      have hdiv : (4 * k) * (4 * k - 1) / 2 = 2 * k * (4 * k - 1) := by
        simpa [show 2 * (2 * k) = 4 * k by ring] using hteven (2 * k)
      rw [ha_eq, hdiv]
      zify [show 1 ≤ 4 * k by omega, show 2 * k ≤ 2 * k * (4 * k - 1) + 4 * k by nlinarith]
      nlinarith [sq_nonneg ((k : ℤ) - 2)]
    · have hk2 : 2 ≤ k := by omega
      apply hgoal (4 * k + 2) (2 * k) (by omega) (by omega)
      have hdiv : (4 * k + 2) * (4 * k + 2 - 1) / 2 = (2 * k + 1) * (4 * k + 1) := by
        have := hteven (2 * k + 1)
        simpa [show 2 * (2 * k + 1) = 4 * k + 2 by ring,
               show 4 * k + 2 - 1 = 4 * k + 1 by omega] using this
      rw [ha_eq, hdiv]
      zify [show 2 * k ≤ (2 * k + 1) * (4 * k + 1) + (4 * k + 2) by nlinarith]
      nlinarith [sq_nonneg ((k : ℤ) - 2)]
    · have hk1 : 1 ≤ k := by omega
      apply hgoal (4 * k + 2) (2 * k + 2) (by omega) (by omega)
      have hdiv : (4 * k + 2) * (4 * k + 2 - 1) / 2 = (2 * k + 1) * (4 * k + 1) := by
        have := hteven (2 * k + 1)
        simpa [show 2 * (2 * k + 1) = 4 * k + 2 by ring,
               show 4 * k + 2 - 1 = 4 * k + 1 by omega] using this
      rw [ha_eq, hdiv]
      zify [show 2 * k + 2 ≤ (2 * k + 1) * (4 * k + 1) + (4 * k + 2) by nlinarith]
      nlinarith [sq_nonneg ((k : ℤ) - 1)]
  exact hle2a.trans (g_two_pow_mono h2a_le)

lemma large_prime_main : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro a p m hm ha _ hp hlt _ hhi
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := by
    have hgt2 : 2 < p := by
      calc 2 < 2 ^ 2 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
        _ < p := hlt
    exact hp.odd_of_ne_two (by omega)
  by_cases ha5 : 5 ≤ a
  · exact large_prime_a_ge_5 hodd hlt ha5 hhi
  · have h2a_le : 2 * a ≤ m - 1 := by
      have hlt2 : 2 ^ (2 * a) < 2 ^ m := by
        calc 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
          _ < 2 ^ a * p := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos a)
          _ < 2 ^ m := hhi
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
      omega
    interval_cases a
    · -- a = 2, m - 1 ≥ 4
      have hg4 : g 4 ≤ 2 := by
        have h := pc_two_pow 2
        have h6 : g 4 ^ 6 ≤ 2 ^ 6 :=
          Nat.le_of_mul_le_mul_right (by simpa using h) (by decide)
        exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp h6
      have hle := g_two_pow_mul_prime_le 2 p hodd hlt
      exact (hle.trans (by simp; omega)).trans
        ((show 8 ≤ g (2 ^ 4) from eight_le_g_16).trans (g_two_pow_mono (by omega)))
    · -- a = 3, m - 1 ≥ 6
      have hle := g_two_pow_mul_prime_le 3 p hodd hlt
      have h40 : g (2 ^ 3 * p) ≤ 40 := hle.trans (by have := g_8_le_5; norm_num at *; omega)
      exact (h40.trans (by have := Erdos1160H3Lower.g_64_ge_93; norm_num; omega)).trans
        (g_two_pow_mono (k := 6) (by omega))
    · -- a = 4, m - 1 ≥ 8
      have hle := g_two_pow_mul_prime_le 4 p hodd hlt
      have hup : g (2 ^ 4 * p) ≤ 2 ^ 11 :=
        hle.trans (by have := g_16_le_124; norm_num at *; omega)
      exact (hup.trans (show 2 ^ 11 ≤ g (2 ^ 8) from two_pow_11_le_g_256)).trans
        (g_two_pow_mono (k := 8) (by omega))

end Erdos1160R2H4R1H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H1 :=
  Erdos1160R2H4R1H3.large_prime_main
