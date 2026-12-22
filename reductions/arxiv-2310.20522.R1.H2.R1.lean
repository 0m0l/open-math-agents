import OMAReductions.R_arxiv_2310_20522_R1
import Mathlib

/-!
# Logarithmic Boolean rectangle covers
Credit: @qixingyiguan

Cover the ordered adjacency relation off the diagonal by r rectangles.
Two bits per rectangle suffice, independently of the rectangle sizes.
H1 is proved below. Applying it also to complements leaves H2, where
no uniform logarithmic bound works even with the better polarity chosen
separately for each graph.
-/

namespace OMA.R_arxiv_2310_20522_R1_H2_R1

open OMA.S_arxiv_2310_20522
open OMA.R_arxiv_2310_20522_R1 (hasLogarithmicLabels_compl_of
  hasLogarithmicLabels_union hasLogarithmicLabels_mono)
open scoped Classical

/-- A logarithmic number of rectangles permits a single decoder for the class. -/
def H1 : Prop :=
  ∀ k : ℕ, HasLogarithmicLabels (fun n => {G : SimpleGraph (Fin n) |
    ∃ (r : ℕ) (L R : Fin r → Set (Fin n)), r ≤ k * (1 + Nat.log 2 n) ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ i, u ∈ L i ∧ v ∈ R i)})

/-- Graphs of high degeneracy in both polarities are required as before.
In addition, for every constant there is a graph exceeding the corresponding
rectangle bound in both polarities. These witnesses may be different graphs. -/
def H2 : Prop :=
  ∀ C : GraphClass, IsHereditary C → IsSmall C →
    (∀ d : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n ∧
      (∃ S : Finset (Fin n), S.Nonempty ∧
        ∀ v ∈ S, d < (S.filter (fun u => G.Adj v u)).card) ∧
      (∃ T : Finset (Fin n), T.Nonempty ∧
        ∀ v ∈ T, d < (T.filter (fun u => Gᶜ.Adj v u)).card)) →
    (∀ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n ∧
      ∀ A : SimpleGraph (Fin n), A = G ∨ A = Gᶜ →
        ∀ (r : ℕ) (L R : Fin r → Set (Fin n)),
          (∀ u v, u ≠ v → (A.Adj u v ↔ ∃ i, u ∈ L i ∧ v ∈ R i)) →
          k * (1 + Nat.log 2 n) < r) →
    HasLogarithmicLabels C

theorem rectangle_labels : H1 := by
  classical
  intro k
  let decode : List Bool → List Bool → Bool := fun a b =>
    decide (∃ i : ℕ, i < a.length / 2 ∧ a[i]? = some true ∧ b[a.length / 2 + i]? = some true)
  refine ⟨2 * k, decode, ?_⟩
  intro n G hG
  obtain ⟨r, L, R, size, cover⟩ := hG
  let bits (v : Fin n) (t : Fin (2 * r)) : Bool :=
    if h : t.val < r then decide (v ∈ L ⟨t.val, h⟩)
    else decide (v ∈ R ⟨t.val - r, by omega⟩)
  let label (v : Fin n) := List.ofFn (bits v)
  have len (v : Fin n) : (label v).length = 2 * r := List.length_ofFn
  have left (v : Fin n) (i : Fin r) : (label v)[i.val]? = some true ↔ v ∈ L i := by
    rw [List.getElem?_eq_getElem (by rw [len]; omega)]
    simp [label, bits, i.isLt]
  have right (v : Fin n) (i : Fin r) : (label v)[r + i.val]? = some true ↔ v ∈ R i := by
    rw [List.getElem?_eq_getElem (by rw [len]; omega)]
    simp [label, bits]
  refine ⟨label, ?_, ?_⟩
  · intro v
    rw [len, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 size
  · intro u v huv
    rw [cover u v huv]
    simp only [decode, decide_eq_true_eq, len, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    constructor
    · rintro ⟨i, hl, hr⟩
      exact ⟨i.val, i.isLt, (left u i).mpr hl, (right v i).mpr hr⟩
    · rintro ⟨i, hi, hl, hr⟩
      exact ⟨⟨i, hi⟩, (left u ⟨i, hi⟩).mp hl, (right v ⟨i, hi⟩).mp hr⟩

theorem main : H1 → H2 → OMA.R_arxiv_2310_20522_R1.H2 := by
  classical
  intro h1 h2 C her small dense
  let D (k : ℕ) : GraphClass := fun n => {G : SimpleGraph (Fin n) |
    ∃ (r : ℕ) (L R : Fin r → Set (Fin n)), r ≤ k * (1 + Nat.log 2 n) ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ i, u ∈ L i ∧ v ∈ R i)}
  by_cases h : ∃ k, ∀ n, ∀ G ∈ C n, G ∈ D k n ∨ Gᶜ ∈ D k n
  · obtain ⟨k, hk⟩ := h
    have hD : HasLogarithmicLabels (D k) := h1 k
    exact hasLogarithmicLabels_mono (fun n G hg => hk n G hg)
      (hasLogarithmicLabels_union hD (hasLogarithmicLabels_compl_of hD))
  apply h2 C her small dense
  intro k
  push Not at h
  obtain ⟨n, G, hg, hn, hc⟩ := h k
  refine ⟨n, G, hg, ?_⟩
  intro A ha r L R cov
  by_contra! le
  have mem : A ∈ D k n := ⟨r, L, R, le, cov⟩
  rcases ha with rfl | rfl
  · exact hn mem
  · exact hc mem

end OMA.R_arxiv_2310_20522_R1_H2_R1
