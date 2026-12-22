import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1
import Mathlib

namespace Q27Erdos1160Prime

open CategoryTheory Filter

-- The finiteness argument below is from the merged proof file
-- proofs/Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1.lean (namespace Erdos1160.Tables).

/-- The group isomorphism classes of a given order. -/
def orderClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n}

/-- A labeled multiplication table which is realized by a group law. -/
def GroupTable (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }

instance {n : ℕ} : Finite (GroupTable n) := by
  unfold GroupTable
  infer_instance

/-- Bundle a labeled table as a finite group. -/
noncomputable abbrev model {n : ℕ} (t : GroupTable n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance

/-- Evaluate a product using the multiplication of the specified bundled group. -/
def product (G : FiniteGrp) (a b : G) : G := a * b

theorem model_mul {n : ℕ} (t : GroupTable n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b

/-- The isomorphism class of a labeled table. -/
noncomputable def groupClass {n : ℕ} (t : GroupTable n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)

theorem iso_of_mul_equiv {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩

theorem range_groupClass (n : ℕ) : Set.range (@groupClass n) = orderClasses n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, Nat.card_fin n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : GroupTable n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply iso_of_mul_equiv e
    intro a b
    exact (congrArg (fun z => e z) (model_mul t a b)).trans (e.apply_symm_apply (e a * e b))

theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  rw [← range_groupClass]
  exact Set.finite_range _

/-- Every positive order is realized, by a cyclic group. -/
theorem one_le_g (n : ℕ) (hn : 0 < n) : 1 ≤ Erdos1160.g n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hne : (orderClasses n).Nonempty :=
    ⟨_, FiniteGrp.of (Multiplicative (ZMod n)), by
      show Nat.card (Multiplicative (ZMod n)) = n
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod], rfl⟩
  exact (Set.ncard_pos (orderClasses_finite n)).mpr hne

/-- Groups of prime order are cyclic, hence pairwise isomorphic. -/
theorem g_prime_le (p : ℕ) (hp : p.Prime) : Erdos1160.g p ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  show (orderClasses p).ncard ≤ 1
  apply (Set.ncard_le_one (orderClasses_finite p)).mpr
  rintro _ ⟨G, hG, rfl⟩ _ ⟨H, hH, rfl⟩
  apply Quotient.sound
  have hGc : IsCyclic G := isCyclic_of_prime_card hG
  have hHc : IsCyclic H := isCyclic_of_prime_card hH
  let f : G ≃* H := mulEquivOfCyclicCardEq (hG.trans hH.symm)
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩

theorem sol : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1.H1 := by
  filter_upwards [eventually_ge_atTop 2] with m hm
  intro n _ _ hn
  have h1 := g_prime_le n hn
  have h2 := one_le_g (2 ^ (m - 2)) (by positivity)
  have h3 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  calc Erdos1160.g n ≤ 1 := h1
    _ ≤ 2 ^ (m - 1) * Erdos1160.g (2 ^ (m - 2)) := by nlinarith

end Q27Erdos1160Prime

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1.H1 := Q27Erdos1160Prime.sol
