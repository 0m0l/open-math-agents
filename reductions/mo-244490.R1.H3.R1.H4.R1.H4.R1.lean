import OMAReductions.R_mo_244490_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
In this case the corner cell `(0, 0, 0)` is covered by piece 3, piece 5 or piece 12. Piece 4 is
fixed away from the corner. Pieces 10 and 11 cannot reach the corner, because every placement of
them at the corner uses one of the cells `(1, 0, 1)`, `(0, 1, 1)`, `(1, 1, 1)` of piece 4.
-/

namespace OMA.R_mo_244490_R1_H3_R1_H4_R1_H4_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 3 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 376

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 5 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 218

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 12 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 376

section

private theorem corner_box : (![0, 0, 0] : Cell) ∈ box := by decide +kernel

private theorem corner_X :
    (![0, 0, 0] : Cell) ∉ (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) := by decide +kernel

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

/-- If a rotated copy of piece 10 or piece 11 has a cell at the origin, then some cell of the copy
has a negative coordinate or is one of `(1, 0, 1)`, `(0, 1, 1)`, `(1, 1, 1)`. -/
private theorem corner_table :
    ∀ L ∈ ([[(0,1,0), (1,1,0), (2,1,0), (1,0,0), (1,1,1)],
      [(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)]] : List (List (ℤ × ℤ × ℤ))),
    ∀ u ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] :
      List (ℤ × ℤ × ℤ)),
    ∀ v ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] :
      List (ℤ × ℤ × ℤ)),
    ∀ w ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] :
      List (ℤ × ℤ × ℤ)),
    u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
      u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1) = 1 →
    ∀ b ∈ L, ∃ q ∈ L,
      (fun e : ℤ × ℤ × ℤ => e.1 < 0 ∨ e.2.1 < 0 ∨ e.2.2 < 0 ∨
        e = (1, 0, 1) ∨ e = (0, 1, 1) ∨ e = (1, 1, 1))
      ((u.1 * q.1 + u.2.1 * q.2.1 + u.2.2 * q.2.2 -
          (u.1 * b.1 + u.2.1 * b.2.1 + u.2.2 * b.2.2),
        v.1 * q.1 + v.2.1 * q.2.1 + v.2.2 * q.2.2 -
          (v.1 * b.1 + v.2.1 * b.2.1 + v.2.2 * b.2.2),
        w.1 * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2 -
          (w.1 * b.1 + w.2.1 * b.2.1 + w.2.2 * b.2.2)) : ℤ × ℤ × ℤ) := by
  decide +kernel

private theorem corner_row {L : List (ℤ × ℤ × ℤ)}
    (hL : L ∈ ([[(0,1,0), (1,1,0), (2,1,0), (1,0,0), (1,1,1)],
      [(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)]] : List (List (ℤ × ℤ × ℤ))))
    {u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℤ}
    (hu : (u1, u2, u3) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] :
      List (ℤ × ℤ × ℤ)))
    (hv : (v1, v2, v3) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] :
      List (ℤ × ℤ × ℤ)))
    (hw : (w1, w2, w3) ∈ ([(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)] :
      List (ℤ × ℤ × ℤ)))
    (hd : u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) +
      u3 * (v1 * w2 - v2 * w1) = 1) :
    ∀ b ∈ L, ∃ q ∈ L, ∃ e : ℤ × ℤ × ℤ,
      e = (u1 * q.1 + u2 * q.2.1 + u3 * q.2.2 -
          (u1 * b.1 + u2 * b.2.1 + u3 * b.2.2),
        v1 * q.1 + v2 * q.2.1 + v3 * q.2.2 -
          (v1 * b.1 + v2 * b.2.1 + v3 * b.2.2),
        w1 * q.1 + w2 * q.2.1 + w3 * q.2.2 -
          (w1 * b.1 + w2 * b.2.1 + w3 * b.2.2)) ∧
      (e.1 < 0 ∨ e.2.1 < 0 ∨ e.2.2 < 0 ∨ e = (1, 0, 1) ∨ e = (0, 1, 1) ∨ e = (1, 1, 1)) := by
  intro b hb
  obtain ⟨q, hq, ho⟩ := corner_table L hL _ hu _ hv _ hw hd b hb
  exact ⟨q, hq, _, rfl, ho⟩

private theorem ten_eq : pieces 10 =
    (([(0,1,0), (1,1,0), (2,1,0), (1,0,0), (1,1,1)] : List (ℤ × ℤ × ℤ)).map
      (fun q : ℤ × ℤ × ℤ => (![q.1, q.2.1, q.2.2] : Cell))).toFinset := by decide +kernel

private theorem eleven_eq : pieces 11 =
    (([(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)] : List (ℤ × ℤ × ℤ)).map
      (fun q : ℤ × ℤ × ℤ => (![q.1, q.2.1, q.2.2] : Cell))).toFinset := by decide +kernel

private theorem X_mem1 : (![1, 0, 1] : Cell) ∈
    (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) := by decide +kernel

private theorem X_mem2 : (![0, 1, 1] : Cell) ∈
    (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) := by decide +kernel

private theorem X_mem3 : (![1, 1, 1] : Cell) ∈
    (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) := by decide +kernel

private theorem no_corner {k : Fin 13} {L : List (ℤ × ℤ × ℤ)}
    (hL : L ∈ ([[(0,1,0), (1,1,0), (2,1,0), (1,0,0), (1,1,1)],
      [(0,0,0), (0,1,0), (1,0,0), (0,1,1), (1,0,1)]] : List (List (ℤ × ℤ × ℤ))))
    (heq : pieces k = (L.map (fun q : ℤ × ℤ × ℤ => (![q.1, q.2.1, q.2.2] : Cell))).toFinset)
    (R : Rotation) (t : Cell)
    (h : (![0, 0, 0] : Cell) ∈ move R t (pieces k)) (hb : move R t (pieces k) ⊆ box)
    (hd : ∀ q ∈ move R t (pieces k),
      q ∉ (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)])) : False := by
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2
  rw [Matrix.det_fin_three] at hdet
  obtain ⟨p, hp, hp0⟩ := Finset.mem_image.1 h
  rw [heq] at hp
  obtain ⟨b, hbA, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
  obtain ⟨q, hq, e, he, ho⟩ := corner_row hL (unit_row _ _ _ (row_norm R 0))
    (unit_row _ _ _ (row_norm R 1)) (unit_row _ _ _ (row_norm R 2))
    (by rw [← hdet]; ring) b hbA
  have hqm : R.val.mulVec (![q.1, q.2.1, q.2.2] : Cell) + t ∈ move R t (pieces k) :=
    Finset.mem_image_of_mem _
      (by rw [heq]; exact List.mem_toFinset.2 (List.mem_map_of_mem hq))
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

theorem main : H1 → H2 → H3 → OMA.R_mo_244490_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3
  let X1 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let A (k : Fin 13) := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ c0 ∈ a k ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell //
    a 4 = X1 ∧ ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) ∧ ¬ (c0 ∈ a 6 ∨ c0 ∈ a 7) ∧
    ¬ (c0 ∈ a 8 ∨ c0 ∈ a 9) ∧ Legal a}
  change Nat.card (A 3) = 376 at h1
  change Nat.card (A 5) = 218 at h2
  change Nat.card (A 12) = 376 at h3
  change Nat.card Target = 970
  have : Finite (A 3) := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite (A 5) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite (A 12) := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have hc0 : c0 ∈ box := corner_box
  have huniq' : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ c ∈ box, ∀ i j,
      c ∈ a i → c ∈ a j → i = j := by
    intro a hL c hc i j hi hj
    obtain ⟨k, _, hk⟩ := hL.2 c hc
    exact (hk i hi).trans (hk j hj).symm
  have huniq : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ i j, c0 ∈ a i → c0 ∈ a j → i = j :=
    fun a hL => huniq' a hL c0 hc0
  have hno1 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k →
      k = 3 ∨ k = 5 ∨ k = 12 → ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) := by
    intro a k hL hk h9k h
    rcases h with h | h | h <;> have hk' := huniq a hL _ _ h hk <;> subst hk' <;>
      exact absurd h9k (by decide)
  have hno2 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k →
      k = 3 ∨ k = 5 ∨ k = 12 → ¬ (c0 ∈ a 6 ∨ c0 ∈ a 7) := by
    intro a k hL hk h9k h
    rcases h with h | h <;> have hk' := huniq a hL _ _ h hk <;> subst hk' <;>
      exact absurd h9k (by decide)
  have hno3 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k →
      k = 3 ∨ k = 5 ∨ k = 12 → ¬ (c0 ∈ a 8 ∨ c0 ∈ a 9) := by
    intro a k hL hk h9k h
    rcases h with h | h <;> have hk' := huniq a hL _ _ h hk <;> subst hk' <;>
      exact absurd h9k (by decide)
  let f : (A 3 ⊕ A 5) ⊕ A 12 → Target
    | Sum.inl (Sum.inl x) =>
        ⟨x.1, x.2.1, hno1 x.1 3 x.2.2.2 x.2.2.1 (by decide),
          hno2 x.1 3 x.2.2.2 x.2.2.1 (by decide), hno3 x.1 3 x.2.2.2 x.2.2.1 (by decide), x.2.2.2⟩
    | Sum.inl (Sum.inr x) =>
        ⟨x.1, x.2.1, hno1 x.1 5 x.2.2.2 x.2.2.1 (by decide),
          hno2 x.1 5 x.2.2.2 x.2.2.1 (by decide), hno3 x.1 5 x.2.2.2 x.2.2.1 (by decide), x.2.2.2⟩
    | Sum.inr x =>
        ⟨x.1, x.2.1, hno1 x.1 12 x.2.2.2 x.2.2.1 (by decide),
          hno2 x.1 12 x.2.2.2 x.2.2.1 (by decide), hno3 x.1 12 x.2.2.2 x.2.2.1 (by decide), x.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) ((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) h <;>
        have hab : a = b := congrArg Subtype.val h <;> subst hab <;>
        first
          | rfl
          | exact absurd (huniq a ha.2.2 _ _ ha.2.1 hb.2.1) (by decide)
    · rintro ⟨a, hX, hn1, hn2, hn3, hL⟩
      obtain ⟨k, hk, _⟩ := hL.2 c0 hc0
      have hd : ∀ j : Fin 13, j ≠ 4 → ∀ q ∈ a j, q ∉ X1 := by
        intro j hj q hq hq'
        exact hj (huniq' a hL q ((hL.1 j).1 hq) j 4 hq (hX ▸ hq'))
      have h4 : c0 ∉ a 4 := by
        rw [hX]
        exact corner_X
      have h10 : c0 ∉ a 10 := by
        intro h
        obtain ⟨hb, R, t, hR⟩ := hL.1 10
        have hd' := hd 10 (by decide)
        rw [hR] at h hb hd'
        exact no_corner (by decide) ten_eq R t h hb hd'
      have h11 : c0 ∉ a 11 := by
        intro h
        obtain ⟨hb, R, t, hR⟩ := hL.1 11
        have hd' := hd 11 (by decide)
        rw [hR] at h hb hd'
        exact no_corner (by decide) eleven_eq R t h hb hd'
      fin_cases k
      · exact (hn1 (Or.inl hk)).elim
      · exact (hn1 (Or.inr (Or.inl hk))).elim
      · exact (hn1 (Or.inr (Or.inr hk))).elim
      · exact ⟨Sum.inl (Sum.inl ⟨a, hX, hk, hL⟩), rfl⟩
      · exact (h4 hk).elim
      · exact ⟨Sum.inl (Sum.inr ⟨a, hX, hk, hL⟩), rfl⟩
      · exact (hn2 (Or.inl hk)).elim
      · exact (hn2 (Or.inr hk)).elim
      · exact (hn3 (Or.inl hk)).elim
      · exact (hn3 (Or.inr hk)).elim
      · exact (h10 hk).elim
      · exact (h11 hk).elim
      · exact ⟨Sum.inr ⟨a, hX, hk, hL⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_sum, h1, h2, h3]

end OMA.R_mo_244490_R1_H3_R1_H4_R1_H4_R1
