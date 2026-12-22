import OMAReductions.R_mo_369515_R1
import Mathlib

/-!
The odd Boolean matrix is reduced to the two families of rank-layer blocks.
Schur–Weyl duality separates the ambient tensor power into symmetric powers,
and reversal splits each odd symmetric power into two explicit binomial matrices.
The expected repeated factors are (X) and (X-1). The next coefficients of the
remaining factors enforce distinctness both within and across the two families.
Credit to Richard Stanley for identifying the isotypic and complement decomposition.
-/

namespace OMA.R_mo_369515_R1_H2_R1

open Finset Polynomial
open OMA.S_mo_369515 (M)

noncomputable section

private abbrev QPoly := Polynomial ℚ

private def factors (p : QPoly) : Finset QPoly :=
  (UniqueFactorizationMonoid.normalizedFactors p).toFinset

private def entry (d i j : ℕ) : ℚ :=
  Nat.choose i j + if i ≤ j then Nat.choose (d - i) (j - i) else 0

private def block (d : ℕ) (sign : ℚ) : Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℚ :=
  fun i j => entry d i j + sign * entry d i (d - j)

private def dimension (i : ℕ) : ℕ := 2 * i + 5

private def baseRoot : Fin 4 → ℚ := ![0, 1, 3, 7]

private def baseAt (i : Fin 4) : QPoly := X - Polynomial.C (baseRoot i)

private def baseFactors : Finset QPoly := univ.image baseAt

private def layerFactors (k : ℕ) : Finset QPoly :=
  baseFactors ∪ (range k).biUnion (fun i =>
    factors (block (dimension i) 1).charpoly ∪ factors (block (dimension i) (-1)).charpoly)

private theorem base_coeff (i : Fin 4) : (baseAt i).nextCoeff = -baseRoot i := by
  simp [baseAt, Polynomial.nextCoeff]

private theorem base_card : baseFactors.card = 4 := by
  have hinj : Function.Injective baseAt := by
    intro i j h
    have hh := congrArg Polynomial.nextCoeff h
    rw [base_coeff, base_coeff] at hh
    have hroot : Function.Injective baseRoot := by decide +kernel
    exact hroot (neg_injective hh)
  rw [baseFactors, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem base_X : (X : QPoly) ∈ baseFactors :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [baseAt, baseRoot]⟩

private theorem base_one : (X - Polynomial.C 1 : QPoly) ∈ baseFactors :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [baseAt, baseRoot]⟩

private theorem base_range {p : QPoly} (hp : p ∈ baseFactors) :
    -7 ≤ p.nextCoeff ∧ p.nextCoeff ≤ 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  rw [base_coeff]
  have h : ∀ i : Fin 4, 0 ≤ baseRoot i ∧ baseRoot i ≤ 7 := by decide +kernel
  have := h i
  constructor <;> linarith

private theorem plusTrace_strictMono :
    StrictMono (fun i : ℕ => (dimension i : ℚ) + 1 + Nat.fib (dimension i + 1)) := by
  intro i j hij
  have hd : dimension i < dimension j := by unfold dimension; omega
  have hc : (dimension i : ℚ) < dimension j := by exact_mod_cast hd
  have hf : (Nat.fib (dimension i + 1) : ℚ) ≤ Nat.fib (dimension j + 1) := by
    exact_mod_cast Nat.fib_mono (show dimension i + 1 ≤ dimension j + 1 by omega)
  linarith

private theorem minusCoeff_strictMono :
    StrictMono (fun i : ℕ => (Nat.fib (dimension i + 1) : ℚ) - dimension i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hd : dimension (i + 1) = dimension i + 2 := by unfold dimension; omega
  have hf : (3 : ℚ) ≤ Nat.fib (dimension i + 2) := by
    exact_mod_cast (show 3 ≤ Nat.fib 4 by decide).trans
      (Nat.fib_mono (show 4 ≤ dimension i + 2 by unfold dimension; omega))
  rw [hd, show dimension i + 2 + 1 = (dimension i + 1) + 2 by omega, Nat.fib_add_two]
  push_cast
  linarith

private theorem layer_card (pos neg : ℕ → QPoly)
    (hp : ∀ i, factors (block (dimension i) 1).charpoly = {X, pos i} ∧
      (pos i).nextCoeff = -((dimension i : ℚ) + 1 + Nat.fib (dimension i + 1)))
    (hq : ∀ i, factors (block (dimension i) (-1)).charpoly = {X, X - Polynomial.C 1, neg i} ∧
      (neg i).nextCoeff = (Nat.fib (dimension i + 1) : ℚ) - dimension i)
    (k : ℕ) : (layerFactors k).card = 2 * k + 4 := by
  have hp_lt (i : ℕ) : (pos i).nextCoeff < -7 := by
    rw [(hp i).2]
    have h := plusTrace_strictMono.monotone (Nat.zero_le i)
    change (dimension 0 : ℚ) + 1 + Nat.fib (dimension 0 + 1) ≤ _ at h
    norm_num [dimension, Nat.fib] at h ⊢
    linarith
  have hq_gt (i : ℕ) : 0 < (neg i).nextCoeff := by
    rw [(hq i).2]
    have h := minusCoeff_strictMono.monotone (Nat.zero_le i)
    change (Nat.fib (dimension 0 + 1) : ℚ) - dimension 0 ≤ _ at h
    norm_num [dimension, Nat.fib] at h ⊢
    linarith
  have hpi : Function.Injective pos := by
    intro i j h
    have hc := congrArg Polynomial.nextCoeff h
    rw [(hp i).2, (hp j).2] at hc
    exact plusTrace_strictMono.injective (neg_injective hc)
  have hqi : Function.Injective neg := by
    intro i j h
    have hc := congrArg Polynomial.nextCoeff h
    rw [(hq i).2, (hq j).2] at hc
    exact minusCoeff_strictMono.injective hc
  have hrepr : layerFactors k = baseFactors ∪ ((range k).image pos ∪ (range k).image neg) := by
    ext f
    simp only [layerFactors, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, (hp _).1, (hq _).1, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hb | ⟨i, hi, hx⟩)
      · exact Or.inl hb
      · rcases hx with ((rfl | rfl) | (rfl | rfl | rfl))
        · exact Or.inl base_X
        · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        · exact Or.inl base_X
        · exact Or.inl base_one
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
    · rintro (hb | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨i, hi, Or.inl (Or.inr rfl)⟩
      · exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr rfl))⟩
  have hd1 : Disjoint baseFactors ((range k).image pos ∪ (range k).image neg) := by
    apply Finset.disjoint_left.mpr
    intro f hb hf
    obtain ⟨hl, hu⟩ := base_range hb
    rcases Finset.mem_union.mp hf with hp' | hq'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp'
      exact (not_lt_of_ge hl) (hp_lt i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq'
      exact (not_lt_of_ge hu) (hq_gt i)
  have hd2 : Disjoint ((range k).image pos) ((range k).image neg) := by
    apply Finset.disjoint_left.mpr
    intro f hp' hq'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp'
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq'
    have hl := hp_lt i
    have hu := hq_gt j
    rw [hi] at hl
    rw [hj] at hu
    linarith
  rw [hrepr, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    base_card, Finset.card_image_of_injective _ hpi, Finset.card_image_of_injective _ hqi,
    Finset.card_range]
  omega

/-- Pass from the ambient Boolean matrix to its odd symmetric powers and reversal blocks.
The symmetric powers of weights one and three together give the four base factors. -/
def H1 : Prop := ∀ k : ℕ, factors (M (2 * k + 3)).charpoly = layerFactors k

/-- Each positive reversal block of odd weight at least five has one irreducible factor
besides X. Its next coefficient is the negative trace of the full block. -/
def H2 : Prop := ∀ i : ℕ, ∃ p : QPoly,
  factors (block (dimension i) 1).charpoly = {X, p} ∧
  p.nextCoeff = -((dimension i : ℚ) + 1 + Nat.fib (dimension i + 1))

/-- Each negative reversal block has one irreducible factor besides X and X-1.
The next coefficient records its trace after removing the eigenvalue one. -/
def H3 : Prop := ∀ i : ℕ, ∃ q : QPoly,
  factors (block (dimension i) (-1)).charpoly = {X, X - Polynomial.C 1, q} ∧
  q.nextCoeff = (Nat.fib (dimension i + 1) : ℚ) - dimension i

theorem main : H1 → H2 → H3 → OMA.R_mo_369515_R1.H2 := by
  intro h1 h2 h3 n hn ho
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 3 := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  subst n
  change (factors (M (2 * k + 3)).charpoly).card = 2 * k + 3 + 1
  choose pos hp using h2
  choose neg hq using h3
  rw [h1 k, layer_card pos neg hp hq]

end

end OMA.R_mo_369515_R1_H2_R1
