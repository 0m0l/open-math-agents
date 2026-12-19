import OMAStatements.S_mo_515077

/-!
Credit: @bigdegenenergy.

H1 is a finite breadth-first search certificate for the five smallest nontrivial
moduli. The search keeps the whole ball at each step and counts newly added
vertices by set difference. Equality of balls at radii 9 and 10 certifies that
no further layers occur. H2 is the complementary range of moduli.
-/

namespace OMA.R_mo_515077_R1

open scoped MatrixGroups
open Function
open OMA.S_mo_515077 (generators HasWordOfLength layerSize)

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    let reduce := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n))
    let s := reduce ModularGroup.S
    let t := reduce ModularGroup.T
    let A : Finset (SL(2, ZMod n)) := {s, s⁻¹, t, t⁻¹}
    let step := fun U : Finset (SL(2, ZMod n)) => U ∪ A.biUnion (fun a => U.image (a * ·))
    let B := fun d : ℕ => step^[d] ({1} : Finset (SL(2, ZMod n)))
    let counts := (([[1,2,2,1], [1,4,9,10], [1,4,10,14,11,6,2],
      [1,4,11,18,22,20,20,16,6,2], [1,4,11,19,26,31,30,18,4]] : List (List ℕ))[n-2]?).getD []
    B 10 = B 9 ∧ ∀ d : Fin 9,
      ((B ((d : ℕ) + 1)) \ (B d)).card = counts[(d : ℕ) + 1]?.getD 0

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ peak : ℕ,
    (∀ d < peak, layerSize n d ≤ layerSize n (d + 1)) ∧
    (∀ d ≥ peak, layerSize n (d + 1) ≤ layerSize n d)

section

private theorem mem_ball {n : ℕ}
    (B : ℕ → Finset (SL(2, ZMod n))) (h0 : B 0 = {1})
    (hs : ∀ d g, g ∈ B (d + 1) ↔
      g ∈ B d ∨ ∃ a ∈ generators n, ∃ x ∈ B d, a * x = g)
    (d : ℕ) (g : SL(2, ZMod n)) :
    g ∈ B d ↔ ∃ e ≤ d, HasWordOfLength n g e := by
  induction d generalizing g with
  | zero =>
    rw [h0, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_rfl, [], rfl, by simp, rfl⟩
    · rintro ⟨e, he, w, hw, _, rfl⟩
      have hz : w.length = 0 := by omega
      simp [List.length_eq_zero_iff.mp hz]
  | succ d ih =>
    rw [hs]
    constructor
    · rintro (hg | ⟨a, ha, x, hx, rfl⟩)
      · obtain ⟨e, he, hw⟩ := (ih g).mp hg
        exact ⟨e, by omega, hw⟩
      · obtain ⟨e, he, w, hw, hmem, rfl⟩ := (ih x).mp hx
        refine ⟨e + 1, by omega, a :: w, by simp [hw], ?_, rfl⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hmem b hb
    · rintro ⟨e, he, w, hw, hmem, rfl⟩
      by_cases h : e ≤ d
      · exact Or.inl ((ih w.prod).mpr ⟨e, h, w, hw, hmem, rfl⟩)
      · cases w with
        | nil => simp at hw; omega
        | cons a w =>
          refine Or.inr ⟨a, hmem a (by simp), w.prod, (ih _).mpr ?_, rfl⟩
          refine ⟨w.length, ?_, w, rfl, ?_, rfl⟩
          · simp only [List.length_cons] at hw
            omega
          · intro b hb
            exact hmem b (List.mem_cons_of_mem _ hb)

private theorem layer_succ {n : ℕ} [DecidableEq (SL(2, ZMod n))]
    {B : ℕ → Finset (SL(2, ZMod n))}
    (hB : ∀ d g, g ∈ B d ↔ ∃ e ≤ d, HasWordOfLength n g e) (d : ℕ) :
    layerSize n (d + 1) = (B (d + 1) \ B d).card := by
  unfold layerSize
  apply Nat.subtype_card
  intro g
  rw [Finset.mem_sdiff, hB, hB]
  constructor
  · rintro ⟨⟨e, he, hw⟩, hn⟩
    have he' : e = d + 1 := by
      by_contra hne
      exact hn ⟨e, by omega, hw⟩
    subst e
    exact ⟨hw, fun i hi hwi => hn ⟨i, by omega, hwi⟩⟩
  · rintro ⟨hw, hn⟩
    exact ⟨⟨d + 1, le_rfl, hw⟩, fun ⟨e, he, hwe⟩ => hn e (by omega) hwe⟩

private theorem layer_zero {n : ℕ} : layerSize n 0 = 1 := by
  unfold layerSize
  rw [← Finset.card_singleton (1 : SL(2, ZMod n))]
  apply Nat.subtype_card
  intro g
  simp only [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨⟨[], rfl, by simp, rfl⟩, fun e he => (Nat.not_lt_zero e he).elim⟩
  · rintro ⟨⟨w, hw, _, rfl⟩, _⟩
    simp [List.length_eq_zero_iff.mp hw]

private theorem padded_unimodal (cs : List ℕ) (p : ℕ)
    (h : ∀ i : Fin cs.length, if (i : ℕ) < p then cs[i]?.getD 0 ≤ cs[(i : ℕ) + 1]?.getD 0
      else cs[(i : ℕ) + 1]?.getD 0 ≤ cs[i]?.getD 0) :
    (∀ d < p, cs[d]?.getD 0 ≤ cs[d + 1]?.getD 0) ∧
    (∀ d ≥ p, cs[d + 1]?.getD 0 ≤ cs[d]?.getD 0) := by
  constructor <;> intro d hd <;> by_cases hi : d < cs.length
  · simpa [hd] using h ⟨d, hi⟩
  · simp [List.getElem?_eq_none (by omega : cs.length ≤ d)]
  · simpa [not_lt_of_ge hd] using h ⟨d, hi⟩
  · simp [List.getElem?_eq_none (by omega : cs.length ≤ d + 1)]

private theorem table_unimodal (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 6) :
    let cs := (([[1,2,2,1], [1,4,9,10], [1,4,10,14,11,6,2],
      [1,4,11,18,22,20,20,16,6,2], [1,4,11,19,26,31,30,18,4]] : List (List ℕ))[n-2]?).getD []
    cs.length ≤ 10 ∧ cs[0]?.getD 0 = 1 ∧ ∃ p : ℕ,
      (∀ d < p, cs[d]?.getD 0 ≤ cs[d + 1]?.getD 0) ∧
      (∀ d ≥ p, cs[d + 1]?.getD 0 ≤ cs[d]?.getD 0) := by
  dsimp only
  interval_cases n
  · exact ⟨by decide, by decide, 1, padded_unimodal _ _ (by decide)⟩
  · exact ⟨by decide, by decide, 3, padded_unimodal _ _ (by decide)⟩
  · exact ⟨by decide, by decide, 3, padded_unimodal _ _ (by decide)⟩
  · exact ⟨by decide, by decide, 4, padded_unimodal _ _ (by decide)⟩
  · exact ⟨by decide, by decide, 5, padded_unimodal _ _ (by decide)⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_515077.main := by
  intro hsmall hlarge n hn
  by_cases hn' : n ≤ 6
  · let reduce := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod n))
    let s := reduce ModularGroup.S
    let t := reduce ModularGroup.T
    let A : Finset (SL(2, ZMod n)) := {s, s⁻¹, t, t⁻¹}
    let step := fun U : Finset (SL(2, ZMod n)) => U ∪ A.biUnion (fun a => U.image (a * ·))
    let B := fun d : ℕ => step^[d] ({1} : Finset (SL(2, ZMod n)))
    let cs := (([[1,2,2,1], [1,4,9,10], [1,4,10,14,11,6,2],
      [1,4,11,18,22,20,20,16,6,2], [1,4,11,19,26,31,30,18,4]] : List (List ℕ))[n-2]?).getD []
    have hcert : B 10 = B 9 ∧ ∀ d : Fin 9,
        ((B ((d : ℕ) + 1)) \ (B d)).card = cs[(d : ℕ) + 1]?.getD 0 := hsmall n hn hn'
    have hstep (d : ℕ) : B (d + 1) = step (B d) := Function.iterate_succ_apply' _ _ _
    have hgen (a : SL(2, ZMod n)) : a ∈ A ↔ a ∈ generators n := by
      simp [A, generators, s, t, reduce]
    have hB := mem_ball B rfl (by
      intro d g
      rw [hstep]
      simp only [step, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, hgen])
    have hfix : ∀ k, B (9 + k) = B 9 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 9 + (k + 1) = (9 + k) + 1 by omega, hstep, ih, ← hstep 9]
        exact hcert.1
    obtain ⟨hlen, hhead, huni⟩ : cs.length ≤ 10 ∧ cs[0]?.getD 0 = 1 ∧ ∃ p : ℕ,
        (∀ d < p, cs[d]?.getD 0 ≤ cs[d + 1]?.getD 0) ∧
        (∀ d ≥ p, cs[d + 1]?.getD 0 ≤ cs[d]?.getD 0) := table_unimodal n hn hn'
    have hprofile (d : ℕ) : layerSize n d = cs[d]?.getD 0 := by
      cases d with
      | zero => rw [layer_zero, hhead]
      | succ d =>
        rw [layer_succ hB d]
        by_cases hd : d < 9
        · exact hcert.2 ⟨d, hd⟩
        · have hb : B d = B 9 := by simpa [Nat.add_sub_of_le (by omega : 9 ≤ d)] using hfix (d - 9)
          have hb' : B (d + 1) = B 9 := by
            rw [show d + 1 = 9 + (d - 9 + 1) by omega]
            exact hfix (d - 9 + 1)
          rw [hb, hb']
          simp [List.getElem?_eq_none (by omega : cs.length ≤ d + 1)]
    simpa only [hprofile] using huni
  · exact hlarge n (by omega)

end OMA.R_mo_515077_R1
