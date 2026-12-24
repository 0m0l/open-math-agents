import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R2.H4.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R2.H4

/-! Remove the heavy-row permutation and partition the canonical layouts by maximum support concurrency and the number of row pairs whose intersection lies outside the support. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2_H4_R1

open Finset
open scoped Classical

private def columns (r : Nat) : Finset (Finset (Fin 6)) :=
  (univ.filter fun m : Fin 64 => r.testBit m.val).image fun m =>
    univ.filter fun i : Fin 6 => m.val.testBit i.val

private lemma normalizeColumns
    (C : Fin 19 → Finset (Fin 6)) (e : Equiv.Perm (Fin 6)) (r : Nat)
    (h : ((univ.filter fun j => 2 ≤ (C j).card).image C) =
      (columns r).image (fun X => X.image e)) :
    ((univ.filter fun j => 2 ≤ ((C j).image e.symm).card).image
      fun j => (C j).image e.symm) = columns r := by
  have hc (j) : ((C j).image e.symm).card = (C j).card :=
    card_image_of_injective _ e.symm.injective
  have undo (X : Finset (Fin 6)) : (X.image e).image e.symm = X := by
    rw [image_image]
    have he : (e.symm : Fin 6 → Fin 6) ∘ e = id := funext e.symm_apply_apply
    rw [he, image_id]
  simp only [hc]
  calc
    _ = (((univ.filter fun j => 2 ≤ (C j).card).image C).image
      (fun X => X.image e.symm)) := by
        rw [image_image]
        ext X
        simp only [mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
    _ = columns r := by
      rw [h, image_image]
      simp only [Function.comp_def, undo, image_id']

private def Exclude (reps : List Nat) : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧
      ∃ (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111),
        (∀ i, k S (a i) = 5) ∧ (∀ j, s j ∈ S) ∧
        let C := fun j => univ.filter fun i => incidence (a i) (s j) = true
        ∃ r ∈ reps, ((univ.filter fun j => 2 ≤ (C j).card).image C) = columns r

-- Maximum heavy degree 3 in the support. Exterior double crossing counts: 0, 1.
def H1 : Prop := Exclude [0x4011010020668, 0x2041010040268, 0x2040010040268, 0x2011401144228, 0x2001401144228, 0x2041010040228, 0x1024004201008]

-- Maximum heavy degree 3 in the support. Exterior double crossing counts: 2.
def H2 : Prop := Exclude [0x4100000120668, 0x4000210020668, 0x4001010020668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2000401144228, 0x100001400144228, 0x2010400144228]

-- Maximum heavy degree 3 in the support. Exterior double crossing counts: 3.
def H3 : Prop := Exclude [0x1011010020668, 0x2011001100668, 0x11401144228]

-- Maximum heavy degree 4 in the support. Exterior double crossing counts: 0, 1.
def H4 : Prop := Exclude [0x1011440020228, 0x2400001140228]

private lemma partition (r : Nat) :
    r ∈ [0x4100000120668, 0x4000210020668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x2011001100668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x2000401144228, 0x100001400144228, 0x2010400144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008] →
    r ∈ ([0x4011010020668, 0x2041010040268, 0x2040010040268, 0x2011401144228, 0x2001401144228, 0x2041010040228, 0x1024004201008] : List Nat) ∨
    r ∈ ([0x4100000120668, 0x4000210020668, 0x4001010020668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2000401144228, 0x100001400144228, 0x2010400144228] : List Nat) ∨
    r ∈ ([0x1011010020668, 0x2011001100668, 0x11401144228] : List Nat) ∨
    r ∈ ([0x1011440020228, 0x2400001140228] : List Nat) := by
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2.H4 := by
  intro h1 h2 h3 h4 incidence hL hP hLL hPP
  dsimp only
  rintro ⟨S, hS, a, s, ha, hs, r, hr, e, he⟩
  let C : Fin 19 → Finset (Fin 6) := fun j => univ.filter fun i => incidence (a i) (s j) = true
  have eq : ((univ.filter fun j => 2 ≤ (C j).card).image C) =
      (columns r).image (fun X => X.image e) := by
    rw [columns, image_image]
    exact he
  let a' : Fin 6 ↪ Fin 111 := e.toEmbedding.trans a
  have rename (j : Fin 19) :
      (univ.filter fun i => incidence (a' i) (s j) = true) = (C j).image e.symm := by
    ext i
    constructor
    · intro hi
      exact mem_image.mpr ⟨e i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩,
        e.symm_apply_apply i⟩
    · intro hi
      obtain ⟨x, hx, hxi⟩ := mem_image.mp hi
      have ex : e i = x := (congrArg e hxi).symm.trans (e.apply_symm_apply x)
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [a', Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, ex] using (mem_filter.mp hx).2⟩
  have layout :
      ((univ.filter fun j => 2 ≤ (univ.filter fun i =>
        incidence (a' i) (s j) = true).card).image
          fun j => univ.filter fun i => incidence (a' i) (s j) = true) = columns r := by
    simpa only [rename] using normalizeColumns C e r eq
  rcases partition r hr with hm | hm | hm | hm
  · exact h1 incidence hL hP hLL hPP ⟨S, hS, a', s, fun i => ha (e i), hs, r, hm, layout⟩
  · exact h2 incidence hL hP hLL hPP ⟨S, hS, a', s, fun i => ha (e i), hs, r, hm, layout⟩
  · exact h3 incidence hL hP hLL hPP ⟨S, hS, a', s, fun i => ha (e i), hs, r, hm, layout⟩
  · exact h4 incidence hL hP hLL hPP ⟨S, hS, a', s, fun i => ha (e i), hs, r, hm, layout⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2_H4_R1
