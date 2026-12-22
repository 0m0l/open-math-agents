import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-!
Split the matrix case with a size-five column by its descending column sizes.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
open Finset

private abbrev Matrix := Fin 12 → Finset (Fin 8)

private def columnSize (R : Matrix) (i : Fin 8) : Nat :=
  (univ.filter fun v => i ∈ R v).card

private def Profile (R : Matrix) (sizes : List Nat) : Prop :=
  ∀ p : Equiv.Perm (Fin 8), Antitone (columnSize R ∘ p) →
    List.ofFn (columnSize R ∘ p) = sizes

private theorem profile_of_sizes {R : Matrix} {sizes : List Nat}
    (hs : Antitone (columnSize R)) (he : List.ofFn (columnSize R) = sizes) :
    Profile R sizes := by
  intro p hp
  have hs' : Antitone (columnSize R ∘ Equiv.refl (Fin 8)) := hs
  have h := Tuple.unique_antitone hp hs'
  rw [h]
  exact he

set_option maxHeartbeats 1000000 in
private theorem profile {R : Matrix}
    (hsize : ∀ i, 3 ≤ (columnSize R i) ∧ (columnSize R i) ≤ 5)
    (horder : ∀ i j, i < j → columnSize R j ≤ (columnSize R i))
    (hp : ∃ i, (columnSize R i) = 5)
    (hex : ∑ i, ((columnSize R i).choose 2 - 1) ≤ 30) :
    List.ofFn (columnSize R) = [5,3,3,3,3,3,3,3] ∨
    List.ofFn (columnSize R) = [5,4,3,3,3,3,3,3] ∨
    List.ofFn (columnSize R) = [5,4,4,3,3,3,3,3] ∨
    List.ofFn (columnSize R) = [5,5,3,3,3,3,3,3] := by
  let d (i : Fin 8) := (columnSize R i)
  let x (i : Fin 8) := (d i).choose 2 - 1
  have hf (i : Fin 8) : (d i = 3 ∧ x i = 2) ∨ (d i = 4 ∧ x i = 5) ∨ (d i = 5 ∧ x i = 9) := by
    have h := hsize i
    change 3 ≤ d i ∧ d i ≤ 5 at h
    have he : d i = 3 ∨ d i = 4 ∨ d i = 5 := by omega
    rcases he with he | he | he <;> simp [x, he, Nat.choose]
  have h0 : d 0 = 5 := by
    obtain ⟨i, hi⟩ := hp
    by_cases he : i = 0
    · simpa [d, he] using hi
    · have h := horder 0 i (Fin.pos_iff_ne_zero.mpr he)
      have := hsize 0
      change columnSize R 0 = 5
      omega
  have hs (i j : Fin 8) (hij : i < j) : d j ≤ d i := horder i j hij
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 ≤ 30 := by
    change ∑ i, x i ≤ 30 at hex
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hex
    change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + x 7)))))) ≤ 30 at hex
    omega
  have h01 := hs 0 1 (by decide)
  have h12 := hs 1 2 (by decide)
  have h23 := hs 2 3 (by decide)
  have h34 := hs 3 4 (by decide)
  have h45 := hs 4 5 (by decide)
  have h56 := hs 5 6 (by decide)
  have h67 := hs 6 7 (by decide)
  have hcase : (d 1 = 3 ∧ d 2 = 3 ∧ d 3 = 3 ∧ d 4 = 3 ∧ d 5 = 3 ∧ d 6 = 3 ∧ d 7 = 3) ∨
      (d 1 = 4 ∧ d 2 = 3 ∧ d 3 = 3 ∧ d 4 = 3 ∧ d 5 = 3 ∧ d 6 = 3 ∧ d 7 = 3) ∨
      (d 1 = 4 ∧ d 2 = 4 ∧ d 3 = 3 ∧ d 4 = 3 ∧ d 5 = 3 ∧ d 6 = 3 ∧ d 7 = 3) ∨
      (d 1 = 5 ∧ d 2 = 3 ∧ d 3 = 3 ∧ d 4 = 3 ∧ d 5 = 3 ∧ d 6 = 3 ∧ d 7 = 3) := by
    have hmin (i : Fin 8) : 3 ≤ d i := (hsize i).1
    have xmin (i : Fin 8) : 2 ≤ x i := by have := hf i; omega
    have hx0 : x 0 = 9 := by have := hf 0; omega
    have hx1 := hf 1
    have hx2 := hf 2
    have hx3 := hf 3
    have h4 := hmin 4
    have h5 := hmin 5
    have h6 := hmin 6
    have h7 := hmin 7
    have x4 := xmin 4
    have x5 := xmin 5
    have x6 := xmin 6
    have x7 := xmin 7
    omega
  have he : List.ofFn (columnSize R) =
      [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7] := rfl
  rw [he, h0]
  simpa only [List.cons.injEq, true_and, and_true] using hcase

private def MatrixValid (R : Matrix) : Prop :=
  (∀ v, (R v).Nonempty) ∧
  (∀ i, 3 ≤ columnSize R i ∧ columnSize R i ≤ 5) ∧
  (∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1) ∧
  (∑ i, (Nat.choose (columnSize R i) 2 - 1)) ≤ 30 ∧
  (¬ ∃ c : Fin 8 → Fin 5, ∀ i j, i ≠ j →
    ((univ.filter fun v => i ∈ R v) ∩ (univ.filter fun v => j ∈ R v)).Nonempty →
      c i ≠ c j)

private def blocks (R : Matrix) : Finset (Finset (Fin 12)) :=
  (univ.image fun i : Fin 8 => univ.filter fun v => i ∈ R v) ∪
    ((univ : Finset (Fin 12)).powersetCard 2).filter fun p =>
      ∀ v ∈ p, ∀ w ∈ p, v ≠ w → Disjoint (R v) (R w)

private def Colorable (R : Matrix) : Prop :=
  ∃ c : blocks R → Fin 12, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H1 : Prop := ∀ R : Matrix, MatrixValid R →
  Profile R [5,3,3,3,3,3,3,3] → Colorable R

def H2 : Prop := ∀ R : Matrix, MatrixValid R →
  Profile R [5,4,3,3,3,3,3,3] → Colorable R

def H3 : Prop := ∀ R : Matrix, MatrixValid R →
  Profile R [5,4,4,3,3,3,3,3] → Colorable R

def H4 : Prop := ∀ R : Matrix, MatrixValid R →
  Profile R [5,5,3,3,3,3,3,3] → Colorable R

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 R h hp
  obtain ⟨hc, hs, ho, _, hl, _, _, he, hn⟩ := h
  have hv : MatrixValid R := ⟨hc, hs, hl, he, hn⟩
  rcases profile hs (fun i j hij => ho hij.le) hp he with h | h | h | h
  · exact h1 R hv (profile_of_sizes ho h)
  · exact h2 R hv (profile_of_sizes ho h)
  · exact h3 R hv (profile_of_sizes ho h)
  · exact h4 R hv (profile_of_sizes ho h)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
