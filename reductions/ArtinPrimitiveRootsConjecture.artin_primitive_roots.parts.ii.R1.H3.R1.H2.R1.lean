import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1
import Mathlib

/-!
A bound for all prime ideals suffices. Each rational prime in the root count
contributes a whole fiber of ideals of norm p. Distinct fibers are disjoint,
so no estimate for any other splitting type is required.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R1

open Polynomial Finset Filter NumberField
open scoped Classical

/-- A uniform upper estimate for prime ideals of bounded norm in the family.
It applies to arbitrary finite subcollections and counts every residue degree. -/
def H1 : Prop :=
  ∀ a : ℤ, 2 ≤ a.natAbs → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, q.Prime → q ≤ x →
      let K := (X^q - C (a : ℚ)).SplittingField
      letI : NumberField K := NumberField.of_module_finite ℚ K
      ∀ S : Finset (Ideal (𝓞 K)), (∀ I ∈ S, I.IsPrime ∧ 0 < Ideal.absNorm I ∧
        Ideal.absNorm I ≤ x) →
        (S.card : ℝ) ≤ x.primeCounting + B * Real.sqrt x * Real.log x *
          ((Module.finrank ℚ K : ℝ) * Real.log x + Real.log (discr K).natAbs)

/-- The local splitting criterion for a monic integral polynomial whose
reduction splits into distinct linear factors. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]), f.Monic → ∀ (p : ℕ) [Fact p.Prime],
    let g := f.map (Int.castRingHom (ZMod p))
    g.Splits → g.roots.Nodup →
    let K := (f.map (Int.castRingHom ℚ)).SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ K
    ∃ S : Finset (Ideal (𝓞 K)), S.card = Module.finrank ℚ K ∧
      ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p

lemma full_roots {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (a : ZMod p)
    (h : Nat.card {z : ZMod p // z ^ q = a} = q) :
    let g : (ZMod p)[X] := X^q - C a
    g.Splits ∧ g.roots.Nodup := by
  let g : (ZMod p)[X] := X^q - C a
  have he : g.roots.toFinset = univ.filter (fun z : ZMod p => z^q = a) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset, g]
    exact Polynomial.mem_nthRoots hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← he] at h
  have hd : g.natDegree = q := natDegree_X_pow_sub_C
  have hc := g.roots.toFinset_card_le
  have hu := g.card_roots'
  exact ⟨splits_iff_card_roots.mpr (show g.roots.card = g.natDegree by omega),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (show g.roots.toFinset.card = g.roots.card by omega)⟩

lemma assemble (K : Type) [Field K] [NumberField K] (x : ℕ) (P : Finset ℕ)
    (hP : P ⊆ x.primesLE)
    (hf : ∀ p ∈ P, ∃ S : Finset (Ideal (𝓞 K)), S.card = Module.finrank ℚ K ∧
      ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p) :
    ∃ S : Finset (Ideal (𝓞 K)), S.card = P.card * Module.finrank ℚ K ∧
      ∀ I ∈ S, I.IsPrime ∧ 0 < Ideal.absNorm I ∧ Ideal.absNorm I ≤ x := by
  choose! F hcard hnorm using hf
  have hd : (P : Set ℕ).PairwiseDisjoint F := by
    intro p hp r hr hpr
    exact disjoint_left.mpr fun {I} hi hj =>
      hpr ((hnorm p hp I hi).2.symm.trans (hnorm r hr I hj).2)
  refine ⟨P.biUnion F, (card_biUnion hd).trans (sum_const_nat hcard), ?_⟩
  intro I hi
  obtain ⟨p, hp, hI⟩ := mem_biUnion.mp hi
  obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.mp (hP hp)
  obtain ⟨hpr, he⟩ := hnorm p hp I hI
  exact ⟨hpr, he.symm ▸ hprime.pos, he.symm ▸ hpx⟩

theorem main : H1 → H2 →
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1.H2 := by
  intro hcount hsplit a ha
  obtain ⟨B, hB, h⟩ := hcount a ha
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with x hx
  intro q hq hqx
  let K := (X^q - C (a : ℚ)).SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let P := x.primesLE.filter fun p => Nat.card {z : ZMod p // z^q = (a : ZMod p)} = q
  obtain ⟨S, hs, hS⟩ := assemble K x P (filter_subset _ _) (by
    intro p hp
    obtain ⟨hp', hr⟩ := mem_filter.mp hp
    let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp').2⟩
    have hloc := hsplit (X^q - C a) (monic_X_pow_sub_C a hq.ne_zero) p
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hloc
    have hh := full_roots hq.pos (a : ZMod p) hr
    let good (g : ℚ[X]) : Prop :=
      let L := g.SplittingField
      letI : NumberField L := NumberField.of_module_finite ℚ L
      ∃ S : Finset (Ideal (𝓞 L)), S.card = Module.finrank ℚ L ∧
        ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p
    have hgood : good ((X^q - C a).map (Int.castRingHom ℚ)) := hloc hh.1 hh.2
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hgood
    exact hgood)
  have hbound := hx q hq hqx S hS
  rw [hs, Nat.cast_mul] at hbound
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  change (P.card : ℝ) ≤ x.primeCounting / (Module.finrank ℚ K : ℝ) +
    B * Real.sqrt x * Real.log x * (Real.log x + Real.log (discr K).natAbs / (Module.finrank ℚ K : ℝ))
  apply (mul_le_mul_iff_left₀ hd).mp
  refine hbound.trans_eq ?_
  field_simp
  ring

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R1
