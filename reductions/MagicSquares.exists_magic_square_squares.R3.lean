import FormalConjectures.Wikipedia.MagicSquares

/-! Search for additive relations among legs of primitive triples with square hypotenuse. -/

namespace OMA.R_MagicSquares_exists_magic_square_squares_R3

/-- A centered progression of squares has a primitive Pythagorean description.
The scale is squared because the common factor is removed from the roots. -/
def H1 : Prop :=
  ∀ c d : ℕ, d < c ^ 2 →
    (IsSquare (c ^ 2 - d) ∧ IsSquare (c ^ 2 + d) ↔
      ∃ k z x y : ℕ, c = k * z ∧ d = k ^ 2 * x ∧
        x.Coprime y ∧ Odd y ∧ x ^ 2 + y ^ 2 = z ^ 4)

/-- Take four primitive triples, with possibly different hypotenuses zᵢ².
Scale to the least common square hypotenuse. The first two scaled legs
must have both their sum and their positive difference on the same list. -/
def H2 : Prop :=
  ∃ z x y : Fin 4 → ℕ,
    (∀ i, 0 < z i ∧ (x i).Coprime (y i) ∧ Odd (y i) ∧
      x i ^ 2 + y i ^ 2 = z i ^ 4) ∧
    let c := Finset.univ.lcm z
    let d := fun i => (c / z i) ^ 2 * x i
    0 < d 0 ∧ d 0 < d 1 ∧ d 1 ≠ 2 * d 0 ∧
      d 0 + d 1 = d 2 ∧ d 0 + d 3 = d 1

section Proof

private lemma assemble (n a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hne : b ≠ 2 * a) (hlt : a + b < n) (hn : IsSquare n)
    (sa : IsSquare (n - a) ∧ IsSquare (n + a))
    (sb : IsSquare (n - b) ∧ IsSquare (n + b))
    (ss : IsSquare (n - (a + b)) ∧ IsSquare (n + (a + b)))
    (sd : IsSquare (n - (b - a)) ∧ IsSquare (n + (b - a))) :
    type_of% @MagicSquares.exists_magic_square_squares := by
  let m : Fin 3 → Fin 3 → ℕ :=
    ![![n + a,       n - (a + b), n + b],
      ![n + (b - a), n,           n - (b - a)],
      ![n - b,       n + (a + b), n - a]]
  let entries := [n + a, n - (a + b), n + b, n + (b - a), n,
    n - (b - a), n - b, n + (a + b), n - a]
  let idx : Fin 3 → Fin 3 → Fin 9 := ![![0, 1, 2], ![3, 4, 5], ![6, 7, 8]]
  have layout (i j : Fin 3) : m i j = entries.get (idx i j) := by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨m, 3 * n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have unique : entries.Nodup := by
      simp [entries]
      omega
    have hi : Function.Injective2 idx := by
      unfold Function.Injective2
      decide
    intro i i' j j' e
    rw [layout, layout] at e
    exact hi (unique.injective_get e)
  · intro i j
    rw [layout]
    have mem := List.get_mem entries (idx i j)
    generalize entries.get (idx i j) = v at mem ⊢
    simp [entries] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by tauto⟩
  · intro i
    fin_cases i <;> simp [m, Fin.sum_univ_three] <;> omega
  · intro j
    fin_cases j <;> simp [m, Fin.sum_univ_three] <;> omega
  · simp [m]
    omega
  · simp [m]
    omega

theorem main : H1 → H2 → type_of% @MagicSquares.exists_magic_square_squares := by
  rintro classify ⟨z, x, y, triples, relations⟩
  let c := Finset.univ.lcm z
  let d := fun i => (c / z i) ^ 2 * x i
  have hc : c ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => (triples i).1.ne'
  have pair (i : Fin 4) : d i < c ^ 2 ∧
      IsSquare (c ^ 2 - d i) ∧ IsSquare (c ^ 2 + d i) := by
    obtain ⟨hz, hcop, hy, he⟩ := triples i
    have hd : z i ∣ c := Finset.dvd_lcm (Finset.mem_univ i)
    have hscale : c = c / z i * z i := (Nat.div_mul_cancel hd).symm
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd) hz
    have hx : x i < z i ^ 2 := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul, show 2 * 2 = 4 by rfl, ← he]
      exact Nat.lt_add_of_pos_right (pow_pos hy.pos 2)
    have hlt : d i < c ^ 2 := by
      calc
        d i < (c / z i) ^ 2 * (z i) ^ 2 := Nat.mul_lt_mul_of_pos_left hx (pow_pos hpos 2)
        _ = c ^ 2 := by rw [← mul_pow, ← hscale]
    exact ⟨hlt, (classify c (d i) hlt).mpr ⟨c / z i, z i, x i, y i, hscale, rfl, hcop, hy, he⟩⟩
  obtain ⟨ha, hab, hne, hs, ht⟩ := relations
  have hsum : d 0 + d 1 = d 2 := hs
  have hdiff : d 1 - d 0 = d 3 := by
    have : d 0 + d 3 = d 1 := ht
    omega
  apply assemble (c ^ 2) (d 0) (d 1) ha hab hne _ ⟨c, pow_two c⟩ (pair 0).2 (pair 1).2
  · rw [hsum]
    exact (pair 2).2
  · rw [hdiff]
    exact (pair 3).2
  · rw [hsum]
    exact (pair 2).1

/- Conversely, the LCM does not restrict the search. Removing the common
square multiplier r² from all four gaps preserves the additive relations. -/
private lemma normalize_gaps (classify : H1) (c : ℕ) (d : Fin 4 → ℕ)
    (hp : ∀ i, d i < c ^ 2 ∧ IsSquare (c ^ 2 - d i) ∧ IsSquare (c ^ 2 + d i))
    (ha : 0 < d 0) (hab : d 0 < d 1) (hne : d 1 ≠ 2 * d 0)
    (hs : d 0 + d 1 = d 2) (ht : d 0 + d 3 = d 1) : H2 := by
  choose k z x y eq gap cop odd pyth using
    fun i => (classify c (d i) (hp i).1).mp (hp i).2
  have hc : 0 < c := by
    have := (hp 0).1
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at this
  have hz (i) : 0 < z i := Nat.pos_of_ne_zero fun e => by
    have := eq i
    rw [e, mul_zero] at this
    omega
  refine ⟨z, x, y, fun i => ⟨hz i, cop i, odd i, pyth i⟩, ?_⟩
  let L := Finset.univ.lcm z
  let D := fun i => (L / z i) ^ 2 * x i
  have hd : L ∣ c := Finset.lcm_dvd fun i _ => ⟨k i, by rw [mul_comm]; exact eq i⟩
  obtain ⟨r, hr⟩ := hd
  have hrp : 0 < r := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hr; omega
  have scale (i : Fin 4) : d i = r ^ 2 * D i := by
    have hi : z i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    have e : k i = r * (L / z i) := by
      apply Nat.mul_right_cancel (hz i)
      rw [← eq i, mul_assoc, Nat.div_mul_cancel hi, mul_comm, hr]
    rw [gap i, e, mul_pow, mul_assoc]
  change 0 < D 0 ∧ D 0 < D 1 ∧ D 1 ≠ 2 * D 0 ∧ D 0 + D 1 = D 2 ∧ D 0 + D 3 = D 1
  rw [scale 0] at ha hab hne hs ht
  rw [scale 1] at hab hne hs ht
  rw [scale 2, ← mul_add] at hs
  rw [scale 3, ← mul_add] at ht
  have hr2 := pow_pos hrp 2
  refine ⟨Nat.pos_of_mul_pos_left ha, (Nat.mul_lt_mul_left hr2).mp hab, ?_,
    Nat.mul_left_cancel hr2 hs, Nat.mul_left_cancel hr2 ht⟩
  intro e
  apply hne
  rw [e]
  ring

private lemma opposite {n u v : ℕ} (hu : 0 < u ∧ IsSquare u) (hv : 0 < v ∧ IsSquare v)
    (hne : u ≠ v) (he : u + v = 2 * n) :
    ∃ d : ℕ, (d < n ∧ IsSquare (n - d) ∧ IsSquare (n + d)) ∧
      0 < d ∧ (u = n + d ∨ v = n + d) := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨v - n, ⟨by omega, ?_, ?_⟩, by omega, Or.inr (by omega)⟩
    · rw [show n - (v - n) = u by omega]; exact hu.2
    · rw [show n + (v - n) = v by omega]; exact hv.2
  · refine ⟨u - n, ⟨by omega, ?_, ?_⟩, by omega, Or.inl (by omega)⟩
    · rw [show n - (u - n) = v by omega]; exact hv.2
    · rw [show n + (u - n) = u by omega]; exact hu.2

private lemma order_gaps (classify : H1) {c a b s t : ℕ}
    (sa : a < c ^ 2 ∧ IsSquare (c ^ 2 - a) ∧ IsSquare (c ^ 2 + a))
    (sb : b < c ^ 2 ∧ IsSquare (c ^ 2 - b) ∧ IsSquare (c ^ 2 + b))
    (ss : s < c ^ 2 ∧ IsSquare (c ^ 2 - s) ∧ IsSquare (c ^ 2 + s))
    (st : t < c ^ 2 ∧ IsSquare (c ^ 2 - t) ∧ IsSquare (c ^ 2 + t))
    (ha : 0 < a) (hab : a < b) (has : a ≠ s) (hat : a ≠ t)
    (rel : (a + b = s ∧ a + t = b) ∨ (a + b = t ∧ a + s = b)) : H2 := by
  rcases rel with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · refine normalize_gaps classify c ![a, b, s, t] ?_ ha hab (show b ≠ 2 * a by omega) hs ht
    intro i
    fin_cases i
    · exact sa
    · exact sb
    · exact ss
    · exact st
  · refine normalize_gaps classify c ![a, b, t, s] ?_ ha hab (show b ≠ 2 * a by omega) ht hs
    intro i
    fin_cases i
    · exact sa
    · exact sb
    · exact st
    · exact ss

private lemma distinct_offsets {n a b p q u v : ℕ}
    (ea : p = n + a ∨ q = n + a) (eb : u = n + b ∨ v = n + b)
    (pu : p ≠ u) (pv : p ≠ v) (qu : q ≠ u) (qv : q ≠ v) : a ≠ b := by omega

/- The two diagonals give the corner gaps a and b. The top row and left
column force the two edge gaps to be their sum and absolute difference. -/
private lemma offsets {n a b s t p q u v f g h j : ℕ}
    (ep : p + q = 2 * n) (eu : u + v = 2 * n) (ef : f + g = 2 * n) (eh : h + j = 2 * n)
    (row : p + f + u = 3 * n) (col : p + h + v = 3 * n)
    (ea : p = n + a ∨ q = n + a) (eb : u = n + b ∨ v = n + b)
    (es : f = n + s ∨ g = n + s) (et : h = n + t ∨ j = n + t)
    (ha : 0 < a) (hb : 0 < b) :
    (a + b = s ∧ (a + t = b ∨ b + t = a)) ∨ (a + b = t ∧ (a + s = b ∨ b + s = a)) := by
  omega

/-- Every solution gives a witness for the same search, including the LCM scaling. -/
theorem necessary : H1 → (type_of% @MagicSquares.exists_magic_square_squares) → H2 := by
  rintro classify ⟨m, w, inj, sq, rows, cols, diag, anti⟩
  simp only [Fin.sum_univ_three] at rows cols
  obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp (sq 1 1).2
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have c0 := cols 0
  have c1 := cols 1
  have hw : w = 3 * c ^ 2 := by omega
  have ep : m 0 0 + m 2 2 = 2 * c ^ 2 := by omega
  have eu : m 0 2 + m 2 0 = 2 * c ^ 2 := by omega
  have ef : m 0 1 + m 2 1 = 2 * c ^ 2 := by omega
  have eh : m 1 0 + m 1 2 = 2 * c ^ 2 := by omega
  have ne {i j k l : Fin 3} (h : ¬(i = k ∧ j = l)) : m i j ≠ m k l := fun e => h (inj e)
  obtain ⟨a, sa, ha, ea⟩ := opposite (sq 0 0) (sq 2 2) (ne (by decide)) ep
  obtain ⟨b, sb, hb, eb⟩ := opposite (sq 0 2) (sq 2 0) (ne (by decide)) eu
  obtain ⟨s, ss, _, es⟩ := opposite (sq 0 1) (sq 2 1) (ne (by decide)) ef
  obtain ⟨t, st, _, et⟩ := opposite (sq 1 0) (sq 1 2) (ne (by decide)) eh
  rw [hw] at r0 c0
  have rel := offsets ep eu ef eh r0 c0 ea eb es et ha hb
  have hab : a ≠ b := by apply distinct_offsets ea eb <;> apply ne <;> decide
  rcases lt_or_gt_of_ne hab with h | h
  · apply order_gaps classify sa sb ss st ha h
    · apply distinct_offsets ea es <;> apply ne <;> decide
    · apply distinct_offsets ea et <;> apply ne <;> decide
    · omega
  · apply order_gaps classify sb sa ss st hb h
    · apply distinct_offsets eb es <;> apply ne <;> decide
    · apply distinct_offsets eb et <;> apply ne <;> decide
    · omega

end Proof

end OMA.R_MagicSquares_exists_magic_square_squares_R3
