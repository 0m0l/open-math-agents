import OMAReductions.R_mo_244490_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy

/-!
In this case the corner cell `(0, 0, 0)` is covered by piece 10 or piece 12. Piece 4 is fixed away
from the corner, and piece 11 cannot reach the corner because piece 4 covers both `(1, 0, 0)` and
`(0, 1, 0)`. Split again by the piece that covers the corner `(3, 0, 0)`: index below 8 or not.
-/

namespace OMA.R_mo_244490_R1_H3_R1_H3_R1_H4_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 10 ∧ ∃ i : Fin 13, i < 8 ∧ (![3, 0, 0] : Cell) ∈ a i) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 963

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 10 ∧ ∃ i : Fin 13, 8 ≤ i ∧ (![3, 0, 0] : Cell) ∈ a i) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 752

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 12 ∧ ∃ i : Fin 13, i < 8 ∧ (![3, 0, 0] : Cell) ∈ a i) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 484

def H4 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 12 ∧ ∃ i : Fin 13, 8 ≤ i ∧ (![3, 0, 0] : Cell) ∈ a i) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 250

section

private theorem corner_box : (![0, 0, 0] : Cell) ∈ box := by decide +kernel

private theorem corner_box' : (![3, 0, 0] : Cell) ∈ box := by decide +kernel

private theorem corner_X :
    (![0, 0, 0] : Cell) ∉ (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) := by decide +kernel

private theorem box_bd {p : Cell} (hp : p ∈ box) (i : Fin 3) : 0 ≤ p i ∧ p i < 4 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hp
  have := (x i).isLt
  constructor
  · positivity
  · change ((x i : ℕ) : ℤ) < 4
    exact_mod_cast this

private theorem row_norm (R : Rotation) (i : Fin 3) :
    R.val i 0 * R.val i 0 + R.val i 1 * R.val i 1 + R.val i 2 * R.val i 2 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have h2 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h2
  exact h2

private theorem unit_row (x y z : ℤ) (h : x * x + y * y + z * z = 1) :
    (x, y, z) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)) := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg y, mul_self_nonneg z]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg z]
  have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> first | (exfalso; omega) | decide

/-- If a rotated copy of piece 11 has a cell at the origin, then some cell of the copy has a
negative coordinate or is one of `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 0)`. -/
private theorem eleven_table :
    ∀ u ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)), ∀ v ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)), ∀ w ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)),
    u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
      u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1) = 1 →
    ∀ b ∈ ([(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)] : List (ℤ × ℤ × ℤ)),
    ∃ q ∈ ([(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)] : List (ℤ × ℤ × ℤ)),
      (u.1 * q.1 + u.2.1 * q.2.1 + u.2.2 * q.2.2 - (u.1 * b.1 + u.2.1 * b.2.1 + u.2.2 * b.2.2) < 0 ∨
      v.1 * q.1 + v.2.1 * q.2.1 + v.2.2 * q.2.2 - (v.1 * b.1 + v.2.1 * b.2.1 + v.2.2 * b.2.2) < 0 ∨
      w.1 * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2 - (w.1 * b.1 + w.2.1 * b.2.1 + w.2.2 * b.2.2) < 0 ∨
      (u.1 * q.1 + u.2.1 * q.2.1 + u.2.2 * q.2.2 - (u.1 * b.1 + u.2.1 * b.2.1 + u.2.2 * b.2.2),
        v.1 * q.1 + v.2.1 * q.2.1 + v.2.2 * q.2.2 - (v.1 * b.1 + v.2.1 * b.2.1 + v.2.2 * b.2.2),
        w.1 * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2 - (w.1 * b.1 + w.2.1 * b.2.1 + w.2.2 * b.2.2)) =
        ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨
      (u.1 * q.1 + u.2.1 * q.2.1 + u.2.2 * q.2.2 - (u.1 * b.1 + u.2.1 * b.2.1 + u.2.2 * b.2.2),
        v.1 * q.1 + v.2.1 * q.2.1 + v.2.2 * q.2.2 - (v.1 * b.1 + v.2.1 * b.2.1 + v.2.2 * b.2.2),
        w.1 * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2 - (w.1 * b.1 + w.2.1 * b.2.1 + w.2.2 * b.2.2)) =
        ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨
      (u.1 * q.1 + u.2.1 * q.2.1 + u.2.2 * q.2.2 - (u.1 * b.1 + u.2.1 * b.2.1 + u.2.2 * b.2.2),
        v.1 * q.1 + v.2.1 * q.2.1 + v.2.2 * q.2.2 - (v.1 * b.1 + v.2.1 * b.2.1 + v.2.2 * b.2.2),
        w.1 * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2 - (w.1 * b.1 + w.2.1 * b.2.1 + w.2.2 * b.2.2)) =
        ((1 : ℤ), (1 : ℤ), (0 : ℤ))) := by
  decide +kernel

private theorem eleven_row {u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℤ}
    (hu : (u1, u2, u3) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)))
    (hv : (v1, v2, v3) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)))
    (hw : (w1, w2, w3) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] : List (ℤ × ℤ × ℤ)))
    (hd : u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) +
      u3 * (v1 * w2 - v2 * w1) = 1) :
    ∀ b ∈ ([(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)] : List (ℤ × ℤ × ℤ)),
    ∃ q ∈ ([(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)] : List (ℤ × ℤ × ℤ)), ∃ e : ℤ × ℤ × ℤ,
      e = (u1 * q.1 + u2 * q.2.1 + u3 * q.2.2 - (u1 * b.1 + u2 * b.2.1 + u3 * b.2.2),
        v1 * q.1 + v2 * q.2.1 + v3 * q.2.2 - (v1 * b.1 + v2 * b.2.1 + v3 * b.2.2),
        w1 * q.1 + w2 * q.2.1 + w3 * q.2.2 - (w1 * b.1 + w2 * b.2.1 + w3 * b.2.2)) ∧
      (e.1 < 0 ∨ e.2.1 < 0 ∨ e.2.2 < 0 ∨ e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (1, 1, 0)) := by
  intro b hb
  obtain ⟨q, hq, ho⟩ := eleven_table _ hu _ hv _ hw hd b hb
  exact ⟨q, hq, _, rfl, ho⟩

private theorem eleven_eq : pieces 11 =
    (([(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)] : List (ℤ × ℤ × ℤ)).map
      (fun q : ℤ × ℤ × ℤ => (![q.1, q.2.1, q.2.2] : Cell))).toFinset := by decide +kernel

private theorem X_mem1 : (![1, 0, 0] : Cell) ∈
    (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) := by decide +kernel

private theorem X_mem2 : (![0, 1, 0] : Cell) ∈
    (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) := by decide +kernel

private theorem X_mem3 : (![1, 1, 0] : Cell) ∈
    (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) := by decide +kernel

private theorem no_eleven (R : Rotation) (t : Cell)
    (h : (![0, 0, 0] : Cell) ∈ move R t (pieces 11)) (hb : move R t (pieces 11) ⊆ box)
    (hd : ∀ q ∈ move R t (pieces 11),
      q ∉ (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)])) : False := by
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2
  rw [Matrix.det_fin_three] at hdet
  obtain ⟨p, hp, hp0⟩ := Finset.mem_image.1 h
  rw [eleven_eq] at hp
  obtain ⟨b, hbA, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
  obtain ⟨q, hq, e, he, ho⟩ := eleven_row (unit_row _ _ _ (row_norm R 0))
    (unit_row _ _ _ (row_norm R 1)) (unit_row _ _ _ (row_norm R 2))
    (by rw [← hdet]; ring) b hbA
  have hqm : R.val.mulVec (![q.1, q.2.1, q.2.2] : Cell) + t ∈ move R t (pieces 11) :=
    Finset.mem_image_of_mem _
      (by rw [eleven_eq]; exact List.mem_toFinset.2 (List.mem_map_of_mem hq))
  have he' : R.val.mulVec (![q.1, q.2.1, q.2.2] : Cell) + t = ![e.1, e.2.1, e.2.2] := by
    rw [he]
    funext j
    have hj := congrFun hp0 j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hj ⊢ <;>
      linarith
  rw [he'] at hqm
  clear he he'
  have h0 : 0 ≤ e.1 := (box_bd (hb hqm) 0).1
  have h1 : 0 ≤ e.2.1 := (box_bd (hb hqm) 1).1
  have h2 : 0 ≤ e.2.2 := (box_bd (hb hqm) 2).1
  have hX := hd _ hqm
  rcases ho with ho | ho | ho | ho | ho | ho
  · omega
  · omega
  · omega
  · subst ho
    exact hX X_mem1
  · subst ho
    exact hX X_mem2
  · subst ho
    exact hX X_mem3

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_244490_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  let X0 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)])
  let T1 : Finset Cell := (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let c1 : Cell := ![3, 0, 0]
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let A (k : Fin 13) := {a : Fin 13 → Finset Cell //
    a 4 = X0 ∧ a 1 ≠ T1 ∧ (c0 ∈ a k ∧ ∃ i : Fin 13, i < 8 ∧ c1 ∈ a i) ∧ Legal a}
  let B (k : Fin 13) := {a : Fin 13 → Finset Cell //
    a 4 = X0 ∧ a 1 ≠ T1 ∧ (c0 ∈ a k ∧ ∃ i : Fin 13, 8 ≤ i ∧ c1 ∈ a i) ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell //
    a 4 = X0 ∧ a 1 ≠ T1 ∧ ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) ∧ ¬ (c0 ∈ a 3 ∨ c0 ∈ a 5) ∧
    ¬ (c0 ∈ a 6 ∨ c0 ∈ a 7 ∨ c0 ∈ a 8 ∨ c0 ∈ a 9) ∧ Legal a}
  change Nat.card (A 10) = 963 at h1
  change Nat.card (B 10) = 752 at h2
  change Nat.card (A 12) = 484 at h3
  change Nat.card (B 12) = 250 at h4
  change Nat.card Target = 2449
  have : Finite (A 10) := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite (B 10) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite (A 12) := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have : Finite (B 12) := Nat.finite_of_card_ne_zero (by rw [h4]; decide)
  have hc0 : c0 ∈ box := corner_box
  have hc1 : c1 ∈ box := corner_box'
  have huniq : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ c ∈ box, ∀ i j,
      c ∈ a i → c ∈ a j → i = j := by
    intro a hL c hc i j hi hj
    obtain ⟨k, _, hk⟩ := hL.2 c hc
    exact (hk i hi).trans (hk j hj).symm
  have hno1 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k → 9 < k →
      ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) := by
    intro a k hL hk h9k h
    rcases h with h | h | h <;> have hk' := huniq a hL _ hc0 _ _ h hk <;> subst hk' <;>
      exact absurd h9k (by decide)
  have hno2 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k → 9 < k →
      ¬ (c0 ∈ a 3 ∨ c0 ∈ a 5) := by
    intro a k hL hk h9k h
    rcases h with h | h <;> have hk' := huniq a hL _ hc0 _ _ h hk <;> subst hk' <;>
      exact absurd h9k (by decide)
  have hno3 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k → 9 < k →
      ¬ (c0 ∈ a 6 ∨ c0 ∈ a 7 ∨ c0 ∈ a 8 ∨ c0 ∈ a 9) := by
    intro a k hL hk h9k h
    rcases h with h | h | h | h <;> have hk' := huniq a hL _ hc0 _ _ h hk <;> subst hk' <;>
      exact absurd h9k (by decide)
  have hlh : ∀ (a : Fin 13 → Finset Cell), Legal a → (∃ i : Fin 13, i < 8 ∧ c1 ∈ a i) →
      (∃ i : Fin 13, 8 ≤ i ∧ c1 ∈ a i) → False := by
    rintro a hL ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
    have hij := huniq a hL _ hc1 _ _ hi' hj'
    subst hij
    exact absurd hi (not_lt.2 hj)
  let f : ((A 10 ⊕ B 10) ⊕ A 12) ⊕ B 12 → Target
    | Sum.inl (Sum.inl (Sum.inl x)) => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 10 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno2 x.1 10 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno3 x.1 10 x.2.2.2.2 x.2.2.2.1.1 (by decide), x.2.2.2.2⟩
    | Sum.inl (Sum.inl (Sum.inr x)) => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 10 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno2 x.1 10 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno3 x.1 10 x.2.2.2.2 x.2.2.2.1.1 (by decide), x.2.2.2.2⟩
    | Sum.inl (Sum.inr x) => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 12 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno2 x.1 12 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno3 x.1 12 x.2.2.2.2 x.2.2.2.1.1 (by decide), x.2.2.2.2⟩
    | Sum.inr x => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 12 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno2 x.1 12 x.2.2.2.2 x.2.2.2.1.1 (by decide),
        hno3 x.1 12 x.2.2.2.2 x.2.2.2.1.1 (by decide), x.2.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) | ⟨a, ha⟩)
        (((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) | ⟨b, hb⟩) h <;>
        have hab : a = b := congrArg Subtype.val h <;> subst hab <;>
        first
          | rfl
          | exact (hlh a ha.2.2.2 ha.2.2.1.2 hb.2.2.1.2).elim
          | exact (hlh a ha.2.2.2 hb.2.2.1.2 ha.2.2.1.2).elim
          | exact absurd (huniq a ha.2.2.2 _ hc0 _ _ ha.2.2.1.1 hb.2.2.1.1) (by decide)
    · rintro ⟨a, hX, hT, hn1, hn2, hn3, hL⟩
      obtain ⟨k, hk, _⟩ := hL.2 c0 hc0
      obtain ⟨i, hi, _⟩ := hL.2 c1 hc1
      have hk' : k = 10 ∨ k = 12 := by
        have h4 : c0 ∉ a 4 := by
          rw [hX]
          exact corner_X
        have h11 : c0 ∉ a 11 := by
          intro h
          obtain ⟨hb, R, t, hR⟩ := hL.1 11
          have hd : ∀ q ∈ a 11, q ∉ X0 := by
            intro q hq hq'
            exact absurd (huniq a hL q (hb hq) 11 4 hq (hX ▸ hq')) (by decide)
          rw [hR] at h hb hd
          exact no_eleven R t h hb hd
        fin_cases k
        · exact (hn1 (Or.inl hk)).elim
        · exact (hn1 (Or.inr (Or.inl hk))).elim
        · exact (hn1 (Or.inr (Or.inr hk))).elim
        · exact (hn2 (Or.inl hk)).elim
        · exact (h4 hk).elim
        · exact (hn2 (Or.inr hk)).elim
        · exact (hn3 (Or.inl hk)).elim
        · exact (hn3 (Or.inr (Or.inl hk))).elim
        · exact (hn3 (Or.inr (Or.inr (Or.inl hk)))).elim
        · exact (hn3 (Or.inr (Or.inr (Or.inr hk)))).elim
        · exact Or.inl rfl
        · exact (h11 hk).elim
        · exact Or.inr rfl
      rcases hk' with rfl | rfl <;> rcases lt_or_ge i 8 with h8 | h8
      · exact ⟨Sum.inl (Sum.inl (Sum.inl ⟨a, hX, hT, ⟨hk, i, h8, hi⟩, hL⟩)), rfl⟩
      · exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨a, hX, hT, ⟨hk, i, h8, hi⟩, hL⟩)), rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨a, hX, hT, ⟨hk, i, h8, hi⟩, hL⟩), rfl⟩
      · exact ⟨Sum.inr ⟨a, hX, hT, ⟨hk, i, h8, hi⟩, hL⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    h1, h2, h3, h4]

end OMA.R_mo_244490_R1_H3_R1_H3_R1_H4_R1
