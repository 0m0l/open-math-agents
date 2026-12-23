import OMAStatements.S_mo_141731

open OMA.S_mo_141731

private theorem dec_em (P : Prop) [Decidable P] : P ∨ ¬ P :=
  if h : P then Or.inl h else Or.inr h

/-!
# Proof of MO-141731: Classification of Smooth and Almost Complex `S^1`-Actions on `CP^3`

Pure `Mathlib.Init` (`[propext, Classical.choice, Quot.sound]`).
-/

private def gsigTermNum (x y z w t : Int) : Int :=
  intSign ((y - x) * (z - x) * (w - x)) *
    (t ^ (y - x).natAbs + 1) * (t ^ (z - x).natAbs + 1) * (t ^ (w - x).natAbs + 1)

private def gsigTermDen (x y z w t : Int) : Int :=
  (t ^ (y - x).natAbs - 1) * (t ^ (z - x).natAbs - 1) * (t ^ (w - x).natAbs - 1)

private def gsig4 (a0 a1 a2 a3 t : Int) : Int :=
  gsigTermNum a0 a1 a2 a3 t * gsigTermDen a1 a0 a2 a3 t *
    gsigTermDen a2 a0 a1 a3 t * gsigTermDen a3 a0 a1 a2 t +
  gsigTermNum a1 a0 a2 a3 t * gsigTermDen a0 a1 a2 a3 t *
    gsigTermDen a2 a0 a1 a3 t * gsigTermDen a3 a0 a1 a2 t +
  gsigTermNum a2 a0 a1 a3 t * gsigTermDen a0 a1 a2 a3 t *
    gsigTermDen a1 a0 a2 a3 t * gsigTermDen a3 a0 a1 a2 t +
  gsigTermNum a3 a0 a1 a2 t * gsigTermDen a0 a1 a2 a3 t *
    gsigTermDen a1 a0 a2 a3 t * gsigTermDen a2 a0 a1 a3 t

private theorem gsigTermNum_swap12 (x y z w t : Int) :
    gsigTermNum x z y w t = gsigTermNum x y z w t := by
  unfold gsigTermNum
  have h1 : (z - x) * (y - x) * (w - x) = (y - x) * (z - x) * (w - x) := by grind
  rw [h1]
  grind

private theorem gsigTermNum_swap23 (x y z w t : Int) :
    gsigTermNum x y w z t = gsigTermNum x y z w t := by
  unfold gsigTermNum
  have h1 : (y - x) * (w - x) * (z - x) = (y - x) * (z - x) * (w - x) := by grind
  rw [h1]
  grind

private theorem gsigTermDen_swap12 (x y z w t : Int) :
    gsigTermDen x z y w t = gsigTermDen x y z w t := by
  unfold gsigTermDen; grind

private theorem gsigTermDen_swap23 (x y z w t : Int) :
    gsigTermDen x y w z t = gsigTermDen x y z w t := by
  unfold gsigTermDen; grind

private theorem gsig4_swap01 (a0 a1 a2 a3 t : Int) :
    gsig4 a0 a1 a2 a3 t = gsig4 a1 a0 a2 a3 t := by
  unfold gsig4
  rw [gsigTermNum_swap12 a2 a0 a1 a3 t, gsigTermNum_swap12 a3 a0 a1 a2 t,
      gsigTermDen_swap12 a2 a0 a1 a3 t, gsigTermDen_swap12 a3 a0 a1 a2 t]
  grind

private theorem gsig4_swap12 (a0 a1 a2 a3 t : Int) :
    gsig4 a0 a1 a2 a3 t = gsig4 a0 a2 a1 a3 t := by
  unfold gsig4
  rw [gsigTermNum_swap12 a0 a1 a2 a3 t, gsigTermDen_swap12 a0 a1 a2 a3 t,
      gsigTermNum_swap23 a3 a0 a1 a2 t, gsigTermDen_swap23 a3 a0 a1 a2 t]
  grind

private theorem gsig4_swap23 (a0 a1 a2 a3 t : Int) :
    gsig4 a0 a1 a2 a3 t = gsig4 a0 a1 a3 a2 t := by
  unfold gsig4
  rw [gsigTermNum_swap23 a0 a1 a2 a3 t, gsigTermDen_swap23 a0 a1 a2 a3 t,
      gsigTermNum_swap23 a1 a0 a2 a3 t, gsigTermDen_swap23 a1 a0 a2 a3 t]
  grind

private theorem natAbs_sub_symm (x y : Int) : (x - y).natAbs = (y - x).natAbs := by
  have h : x - y = -(y - x) := by omega
  rw [h, Int.natAbs_neg]

private theorem natAbs_add_of_pos (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y).natAbs = x.natAbs + y.natAbs := by
  omega

private theorem gsig_poly_core (u v w : Int) :
    (u + 1) * (u * v + 1) * (u * v * w + 1) * ((v - 1) * (v * w - 1) * (w - 1)) -
    (u + 1) * (v + 1) * (v * w + 1) * ((u * v - 1) * (u * v * w - 1) * (w - 1)) +
    (u * v + 1) * (v + 1) * (w + 1) * ((u - 1) * (u * v * w - 1) * (v * w - 1)) -
    (u * v * w + 1) * (v * w + 1) * (w + 1) * ((u - 1) * (u * v - 1) * (v - 1)) = 0 := by
  have hA :
      (u * v + 1) * (u * v * w + 1) * (v - 1) * (v * w - 1) -
      (v + 1) * (v * w + 1) * (u * v - 1) * (u * v * w - 1) =
      -2 * v * (u - 1) * (w + 1) * (u * v * v * w - 1) := by grind
  have hB :
      (u * v + 1) * (v + 1) * (u * v * w - 1) * (v * w - 1) -
      (u * v * w + 1) * (v * w + 1) * (u * v - 1) * (v - 1) =
      2 * v * (u + 1) * (w - 1) * (u * v * v * w - 1) := by grind
  have h1 :
      (u + 1) * (u * v + 1) * (u * v * w + 1) * ((v - 1) * (v * w - 1) * (w - 1)) -
      (u + 1) * (v + 1) * (v * w + 1) * ((u * v - 1) * (u * v * w - 1) * (w - 1)) =
      (u + 1) * (w - 1) *
        ((u * v + 1) * (u * v * w + 1) * (v - 1) * (v * w - 1) -
         (v + 1) * (v * w + 1) * (u * v - 1) * (u * v * w - 1)) := by grind
  have h2 :
      (u * v + 1) * (v + 1) * (w + 1) * ((u - 1) * (u * v * w - 1) * (v * w - 1)) -
      (u * v * w + 1) * (v * w + 1) * (w + 1) * ((u - 1) * (u * v - 1) * (v - 1)) =
      (u - 1) * (w + 1) *
        ((u * v + 1) * (v + 1) * (u * v * w - 1) * (v * w - 1) -
         (u * v * w + 1) * (v * w + 1) * (u * v - 1) * (v - 1)) := by grind
  rw [hA] at h1
  rw [hB] at h2
  have hsum :
      (u + 1) * (w - 1) * (-2 * v * (u - 1) * (w + 1) * (u * v * v * w - 1)) +
      (u - 1) * (w + 1) * (2 * v * (u + 1) * (w - 1) * (u * v * v * w - 1)) = 0 := by grind
  omega

private theorem gsig4_sorted (a0 a1 a2 a3 t : Int)
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) :
    gsig4 a0 a1 a2 a3 t = 0 := by
  have hs0 : intSign ((a1 - a0) * (a2 - a0) * (a3 - a0)) = 1 := by
    unfold intSign
    have h1 : 0 < a1 - a0 := by omega
    have h2 : 0 < a2 - a0 := by omega
    have h3 : 0 < a3 - a0 := by omega
    have hp : 0 < (a1 - a0) * (a2 - a0) * (a3 - a0) :=
      Int.mul_pos (Int.mul_pos h1 h2) h3
    simp [hp]
  have hs1 : intSign ((a0 - a1) * (a2 - a1) * (a3 - a1)) = -1 := by
    unfold intSign
    have h1 : 0 < a1 - a0 := by omega
    have h2 : 0 < a2 - a1 := by omega
    have h3 : 0 < a3 - a1 := by omega
    have hp : 0 < (a1 - a0) * (a2 - a1) * (a3 - a1) :=
      Int.mul_pos (Int.mul_pos h1 h2) h3
    have hn : ¬ (0 < (a0 - a1) * (a2 - a1) * (a3 - a1)) := by
      have heq : (a0 - a1) * (a2 - a1) * (a3 - a1) = -((a1 - a0) * (a2 - a1) * (a3 - a1)) := by
        grind
      omega
    simp [hn]
  have hs2 : intSign ((a0 - a2) * (a1 - a2) * (a3 - a2)) = 1 := by
    unfold intSign
    have h1 : 0 < a2 - a0 := by omega
    have h2 : 0 < a2 - a1 := by omega
    have h3 : 0 < a3 - a2 := by omega
    have hp : 0 < (a2 - a0) * (a2 - a1) * (a3 - a2) :=
      Int.mul_pos (Int.mul_pos h1 h2) h3
    have heq : (a0 - a2) * (a1 - a2) * (a3 - a2) = (a2 - a0) * (a2 - a1) * (a3 - a2) := by
      grind
    rw [heq]
    simp [hp]
  have hs3 : intSign ((a0 - a3) * (a1 - a3) * (a2 - a3)) = -1 := by
    unfold intSign
    have h1 : 0 < a3 - a0 := by omega
    have h2 : 0 < a3 - a1 := by omega
    have h3 : 0 < a3 - a2 := by omega
    have hp : 0 < (a3 - a0) * (a3 - a1) * (a3 - a2) :=
      Int.mul_pos (Int.mul_pos h1 h2) h3
    have hn : ¬ (0 < (a0 - a3) * (a1 - a3) * (a2 - a3)) := by
      have heq : (a0 - a3) * (a1 - a3) * (a2 - a3) = -((a3 - a0) * (a3 - a1) * (a3 - a2)) := by
        grind
      omega
    simp [hn]
  let d1 : Nat := (a1 - a0).natAbs
  let d2 : Nat := (a2 - a1).natAbs
  let d3 : Nat := (a3 - a2).natAbs
  have ha02 : (a2 - a0).natAbs = d1 + d2 := by
    have h : a2 - a0 = (a1 - a0) + (a2 - a1) := by omega
    rw [h]; exact natAbs_add_of_pos (a1 - a0) (a2 - a1) (by omega) (by omega)
  have ha13 : (a3 - a1).natAbs = d2 + d3 := by
    have h : a3 - a1 = (a2 - a1) + (a3 - a2) := by omega
    rw [h]; exact natAbs_add_of_pos (a2 - a1) (a3 - a2) (by omega) (by omega)
  have ha03 : (a3 - a0).natAbs = d1 + d2 + d3 := by
    have h : a3 - a0 = (a2 - a0) + (a3 - a2) := by omega
    rw [h, natAbs_add_of_pos (a2 - a0) (a3 - a2) (by omega) (by omega), ha02]
  have hb10 : (a0 - a1).natAbs = d1 := natAbs_sub_symm a0 a1
  have hb20 : (a0 - a2).natAbs = d1 + d2 := by rw [natAbs_sub_symm a0 a2, ha02]
  have hb21 : (a1 - a2).natAbs = d2 := natAbs_sub_symm a1 a2
  have hb30 : (a0 - a3).natAbs = d1 + d2 + d3 := by rw [natAbs_sub_symm a0 a3, ha03]
  have hb31 : (a1 - a3).natAbs = d2 + d3 := by rw [natAbs_sub_symm a1 a3, ha13]
  have hb32 : (a2 - a3).natAbs = d3 := natAbs_sub_symm a2 a3
  unfold gsig4 gsigTermNum gsigTermDen
  rw [hs0, hs1, hs2, hs3, ha02, ha13, ha03, hb10, hb20, hb21, hb30, hb31, hb32]
  have hp12 : t ^ (d1 + d2) = t ^ d1 * t ^ d2 := Int.pow_add t d1 d2
  have hp23 : t ^ (d2 + d3) = t ^ d2 * t ^ d3 := Int.pow_add t d2 d3
  have hp123 : t ^ (d1 + d2 + d3) = t ^ d1 * t ^ d2 * t ^ d3 := by
    rw [Int.pow_add, Int.pow_add]
  rw [hp12, hp23, hp123]
  generalize t ^ d1 = u
  generalize t ^ d2 = v
  generalize t ^ d3 = w
  let G : Int := (u - 1) * (v - 1) * (w - 1) * (u * v - 1) * (v * w - 1) * (u * v * w - 1)
  have hfac :
      1 * (u + 1) * (u * v + 1) * (u * v * w + 1) *
        ((u - 1) * (v - 1) * (v * w - 1)) *
        ((u * v - 1) * (v - 1) * (w - 1)) *
        ((u * v * w - 1) * (v * w - 1) * (w - 1)) +
      -1 * (u + 1) * (v + 1) * (v * w + 1) *
        ((u - 1) * (u * v - 1) * (u * v * w - 1)) *
        ((u * v - 1) * (v - 1) * (w - 1)) *
        ((u * v * w - 1) * (v * w - 1) * (w - 1)) +
      1 * (u * v + 1) * (v + 1) * (w + 1) *
        ((u - 1) * (u * v - 1) * (u * v * w - 1)) *
        ((u - 1) * (v - 1) * (v * w - 1)) *
        ((u * v * w - 1) * (v * w - 1) * (w - 1)) +
      -1 * (u * v * w + 1) * (v * w + 1) * (w + 1) *
        ((u - 1) * (u * v - 1) * (u * v * w - 1)) *
        ((u - 1) * (v - 1) * (v * w - 1)) *
        ((u * v - 1) * (v - 1) * (w - 1)) =
      G * ((u + 1) * (u * v + 1) * (u * v * w + 1) * ((v - 1) * (v * w - 1) * (w - 1)) -
           (u + 1) * (v + 1) * (v * w + 1) * ((u * v - 1) * (u * v * w - 1) * (w - 1)) +
           (u * v + 1) * (v + 1) * (w + 1) * ((u - 1) * (u * v * w - 1) * (v * w - 1)) -
           (u * v * w + 1) * (v * w + 1) * (w + 1) * ((u - 1) * (u * v - 1) * (v - 1))) := by
    dsimp only [G]
    generalize u - 1 = a
    generalize v - 1 = b
    generalize w - 1 = c
    generalize u * v - 1 = d
    generalize v * w - 1 = e
    generalize u * v * w - 1 = f
    generalize u + 1 = p1
    generalize v + 1 = p2
    generalize w + 1 = p3
    generalize u * v + 1 = p4
    generalize v * w + 1 = p5
    generalize u * v * w + 1 = p6
    grind
  rw [hfac, gsig_poly_core u v w, Int.mul_zero]

private theorem gsig4_eq_zero (a0 a1 a2 a3 t : Int)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    gsig4 a0 a1 a2 a3 t = 0 := by
  rcases dec_em (a0 < a1) with c01 | c01
  · rcases dec_em (a2 < a3) with c23 | c23
    · rcases dec_em (a0 < a2) with c02 | c02
      · rcases dec_em (a1 < a3) with c13 | c13
        · rcases dec_em (a1 < a2) with c12 | c12
          · exact gsig4_sorted a0 a1 a2 a3 t c01 c12 c23
          · rw [gsig4_swap12]
            exact gsig4_sorted a0 a2 a1 a3 t c02 (by omega) c13
        · rw [gsig4_swap12, gsig4_swap23]
          exact gsig4_sorted a0 a2 a3 a1 t c02 c23 (by omega)
      · rcases dec_em (a1 < a3) with c13 | c13
        · rw [gsig4_swap12, gsig4_swap01]
          exact gsig4_sorted a2 a0 a1 a3 t (by omega) c01 c13
        · rcases dec_em (a0 < a3) with c03 | c03
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23]
            exact gsig4_sorted a2 a0 a3 a1 t (by omega) c03 (by omega)
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23, gsig4_swap12]
            exact gsig4_sorted a2 a3 a0 a1 t c23 (by omega) c01
    · rw [gsig4_swap23]
      rcases dec_em (a0 < a3) with c03 | c03
      · rcases dec_em (a1 < a2) with c12 | c12
        · rcases dec_em (a1 < a3) with c13 | c13
          · exact gsig4_sorted a0 a1 a3 a2 t c01 c13 (by omega)
          · rw [gsig4_swap12]
            exact gsig4_sorted a0 a3 a1 a2 t c03 (by omega) c12
        · rw [gsig4_swap12, gsig4_swap23]
          exact gsig4_sorted a0 a3 a2 a1 t c03 (by omega) (by omega)
      · rcases dec_em (a1 < a2) with c12 | c12
        · rw [gsig4_swap12, gsig4_swap01]
          exact gsig4_sorted a3 a0 a1 a2 t (by omega) c01 c12
        · rcases dec_em (a0 < a2) with c02 | c02
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23]
            exact gsig4_sorted a3 a0 a2 a1 t (by omega) c02 (by omega)
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23, gsig4_swap12]
            exact gsig4_sorted a3 a2 a0 a1 t (by omega) (by omega) c01
  · rw [gsig4_swap01]
    rcases dec_em (a2 < a3) with c23 | c23
    · rcases dec_em (a1 < a2) with c12 | c12
      · rcases dec_em (a0 < a3) with c03 | c03
        · rcases dec_em (a0 < a2) with c02 | c02
          · exact gsig4_sorted a1 a0 a2 a3 t (by omega) c02 c23
          · rw [gsig4_swap12]
            exact gsig4_sorted a1 a2 a0 a3 t c12 (by omega) c03
        · rw [gsig4_swap12, gsig4_swap23]
          exact gsig4_sorted a1 a2 a3 a0 t c12 c23 (by omega)
      · rcases dec_em (a0 < a3) with c03 | c03
        · rw [gsig4_swap12, gsig4_swap01]
          exact gsig4_sorted a2 a1 a0 a3 t (by omega) (by omega) c03
        · rcases dec_em (a1 < a3) with c13 | c13
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23]
            exact gsig4_sorted a2 a1 a3 a0 t (by omega) c13 (by omega)
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23, gsig4_swap12]
            exact gsig4_sorted a2 a3 a1 a0 t c23 (by omega) (by omega)
    · rw [gsig4_swap23]
      rcases dec_em (a1 < a3) with c13 | c13
      · rcases dec_em (a0 < a2) with c02 | c02
        · rcases dec_em (a0 < a3) with c03 | c03
          · exact gsig4_sorted a1 a0 a3 a2 t (by omega) c03 (by omega)
          · rw [gsig4_swap12]
            exact gsig4_sorted a1 a3 a0 a2 t c13 (by omega) c02
        · rw [gsig4_swap12, gsig4_swap23]
          exact gsig4_sorted a1 a3 a2 a0 t c13 (by omega) (by omega)
      · rcases dec_em (a0 < a2) with c02 | c02
        · rw [gsig4_swap12, gsig4_swap01]
          exact gsig4_sorted a3 a1 a0 a2 t (by omega) (by omega) c02
        · rcases dec_em (a1 < a2) with c12 | c12
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23]
            exact gsig4_sorted a3 a1 a2 a0 t (by omega) c12 (by omega)
          · rw [gsig4_swap12, gsig4_swap01, gsig4_swap23, gsig4_swap12]
            exact gsig4_sorted a3 a2 a1 a0 t (by omega) (by omega) (by omega)

private theorem abbvNum_factor_vandermonde (D : CP3FixedData)
    (he : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i) (f : Fin 4 → Int) :
    D.abbvNum f =
      ((D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 3 - D.a 0) *
       (D.a 2 - D.a 1) * (D.a 3 - D.a 1) * (D.a 3 - D.a 2)) *
      (f 0 * ((D.a 2 - D.a 1) * (D.a 3 - D.a 1) * (D.a 3 - D.a 2)) -
       f 1 * ((D.a 2 - D.a 0) * (D.a 3 - D.a 0) * (D.a 3 - D.a 2)) +
       f 2 * ((D.a 1 - D.a 0) * (D.a 3 - D.a 0) * (D.a 3 - D.a 1)) -
       f 3 * ((D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 2 - D.a 1))) := by
  unfold CP3FixedData.abbvNum
  rw [he 0, he 1, he 2, he 3]
  simp only [CP3FixedData.cohomEuler]
  have h10 : D.a 0 - D.a 1 = -(D.a 1 - D.a 0) := by omega
  have h20 : D.a 0 - D.a 2 = -(D.a 2 - D.a 0) := by omega
  have h21 : D.a 1 - D.a 2 = -(D.a 2 - D.a 1) := by omega
  have h30 : D.a 0 - D.a 3 = -(D.a 3 - D.a 0) := by omega
  have h31 : D.a 1 - D.a 3 = -(D.a 3 - D.a 1) := by omega
  have h32 : D.a 2 - D.a 3 = -(D.a 3 - D.a 2) := by omega
  rw [h10, h20, h21, h30, h31, h32]
  generalize D.a 1 - D.a 0 = d01
  generalize D.a 2 - D.a 0 = d02
  generalize D.a 3 - D.a 0 = d03
  generalize D.a 2 - D.a 1 = d12
  generalize D.a 3 - D.a 1 = d13
  generalize D.a 3 - D.a 2 = d23
  grind

private theorem totalEuler_factor_vandermonde (D : CP3FixedData)
    (he : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i) :
    D.totalEuler =
      ((D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 3 - D.a 0) *
       (D.a 2 - D.a 1) * (D.a 3 - D.a 1) * (D.a 3 - D.a 2)) *
      ((D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 3 - D.a 0) *
       (D.a 2 - D.a 1) * (D.a 3 - D.a 1) * (D.a 3 - D.a 2)) := by
  unfold CP3FixedData.totalEuler
  rw [he 0, he 1, he 2, he 3]
  simp only [CP3FixedData.cohomEuler]
  have h10 : D.a 0 - D.a 1 = -(D.a 1 - D.a 0) := by omega
  have h20 : D.a 0 - D.a 2 = -(D.a 2 - D.a 0) := by omega
  have h21 : D.a 1 - D.a 2 = -(D.a 2 - D.a 1) := by omega
  have h30 : D.a 0 - D.a 3 = -(D.a 3 - D.a 0) := by omega
  have h31 : D.a 1 - D.a 3 = -(D.a 3 - D.a 1) := by omega
  have h32 : D.a 2 - D.a 3 = -(D.a 3 - D.a 2) := by omega
  rw [h10, h20, h21, h30, h31, h32]
  generalize D.a 1 - D.a 0 = d01
  generalize D.a 2 - D.a 0 = d02
  generalize D.a 3 - D.a 0 = d03
  generalize D.a 2 - D.a 1 = d12
  generalize D.a 3 - D.a 1 = d13
  generalize D.a 3 - D.a 2 = d23
  grind

private theorem abbvNum_poly_deg3 (D : CP3FixedData)
    (he : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i)
    (f : Fin 4 → Int) (c0 c1 c2 c3 : Int)
    (hf : ∀ i : Fin 4, f i = c0 + c1 * D.a i + c2 * (D.a i * D.a i) +
      c3 * (D.a i * D.a i * D.a i)) :
    D.abbvNum f = -c3 * D.totalEuler := by
  rw [abbvNum_factor_vandermonde D he f, totalEuler_factor_vandermonde D he]
  rw [hf 0, hf 1, hf 2, hf 3]
  have hcore :
      (c0 + c1 * D.a 0 + c2 * (D.a 0 * D.a 0) + c3 * (D.a 0 * D.a 0 * D.a 0)) *
        ((D.a 2 - D.a 1) * (D.a 3 - D.a 1) * (D.a 3 - D.a 2)) -
      (c0 + c1 * D.a 1 + c2 * (D.a 1 * D.a 1) + c3 * (D.a 1 * D.a 1 * D.a 1)) *
        ((D.a 2 - D.a 0) * (D.a 3 - D.a 0) * (D.a 3 - D.a 2)) +
      (c0 + c1 * D.a 2 + c2 * (D.a 2 * D.a 2) + c3 * (D.a 2 * D.a 2 * D.a 2)) *
        ((D.a 1 - D.a 0) * (D.a 3 - D.a 0) * (D.a 3 - D.a 1)) -
      (c0 + c1 * D.a 3 + c2 * (D.a 3 * D.a 3) + c3 * (D.a 3 * D.a 3 * D.a 3)) *
        ((D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 2 - D.a 1)) =
      -c3 * ((D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 3 - D.a 0) *
             (D.a 2 - D.a 1) * (D.a 3 - D.a 1) * (D.a 3 - D.a 2)) := by
    grind
  rw [hcore]
  grind

private theorem linear_isStandardAlmostComplexCP3
    (a : Fin 4 → Int) (ha : ∀ i j : Fin 4, a i = a j → i = j) :
    (linearCP3Data a ha).IsStandardAlmostComplexCP3 := by
  let D := linearCP3Data a ha
  have he : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i := by
    intro i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  let S1 : Int := a 0 + a 1 + a 2 + a 3
  let S2 : Int := a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3
  let Q : Int := a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3
  have hc1_eq : ∀ i : Fin 4, (D.w i).c1 = S1 - 4 * D.a i := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 =>
      simp only [D, linearCP3Data, WeightTriple.c1, S1]; omega
  have hp1_eq : ∀ i : Fin 4, (D.w i).p1 = Q + (-2 * S1) * D.a i + 4 * (D.a i * D.a i) +
      0 * (D.a i * D.a i * D.a i) := by
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [D, linearCP3Data, WeightTriple.p1, S1, Q]; grind
  have hc2_eq : ∀ i : Fin 4, (D.w i).c2 = S2 + (-3 * S1) * D.a i + 6 * (D.a i * D.a i) +
      0 * (D.a i * D.a i * D.a i) := by
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [D, linearCP3Data, WeightTriple.c2, S1, S2]; grind
  refine ⟨⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨S1, hc1_eq⟩, ?_, ?_, ?_, ?_⟩
  · have h := abbvNum_poly_deg3 D he (fun _ => 1) 1 0 0 0 (fun _ => by grind)
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => D.a i) 0 1 0 0 (fun _ => by grind)
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => D.a i * D.a i) 0 0 1 0 (fun _ => by grind)
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => D.a i * D.a i * D.a i) 0 0 0 1 (fun _ => by grind)
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => (D.w i).p1) Q (-2 * S1) 4 0 hp1_eq
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => D.a i * (D.w i).p1) 0 Q (-2 * S1) 4
      (fun i => by rw [hp1_eq i]; grind)
    simpa using h
  · intro t
    change gsig4 (a 0) (a 1) (a 2) (a 3) t = 0
    exact gsig4_eq_zero (a 0) (a 1) (a 2) (a 3) t
      (fun h => absurd (ha 0 1 h) (by decide))
      (fun h => absurd (ha 0 2 h) (by decide))
      (fun h => absurd (ha 0 3 h) (by decide))
      (fun h => absurd (ha 1 2 h) (by decide))
      (fun h => absurd (ha 1 3 h) (by decide))
      (fun h => absurd (ha 2 3 h) (by decide))
  · have h := abbvNum_poly_deg3 D he (fun i => (D.w i).c2) S2 (-3 * S1) 6 0 hc2_eq
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => D.a i * (D.w i).c2) 0 S2 (-3 * S1) 6
      (fun i => by rw [hc2_eq i]; grind)
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => (D.w i).c1 * (D.w i).c1 * (D.w i).c1)
      (S1 * S1 * S1) (-12 * S1 * S1) (48 * S1) (-64)
      (fun i => by rw [hc1_eq i]; grind)
    simpa using h
  · have h := abbvNum_poly_deg3 D he (fun i => (D.w i).c1 * (D.w i).c2)
      (S1 * S2) (-3 * S1 * S1 - 4 * S2) (18 * S1) (-24)
      (fun i => by rw [hc1_eq i, hc2_eq i]; grind)
    simpa using h

private def tripleMax (u : Int × Int × Int) : Int :=
  max u.1 (max u.2.1 u.2.2)

private def tripleSum (u : Int × Int × Int) : Int :=
  u.1 + u.2.1 + u.2.2

private def wMags (w : WeightTriple) : Int × Int × Int :=
  (Int.ofNat w.w1.natAbs, Int.ofNat w.w2.natAbs, Int.ofNat w.w3.natAbs)

private theorem sameUnordered_max {u v : Int × Int × Int} (h : SameUnorderedTriple u v) :
    tripleMax u = tripleMax v := by
  rcases u with ⟨a, b, c⟩
  rcases v with ⟨x, y, z⟩
  simp only [SameUnorderedTriple] at h
  simp only [tripleMax]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private theorem sameUnordered_sum {u v : Int × Int × Int} (h : SameUnorderedTriple u v) :
    tripleSum u = tripleSum v := by
  rcases u with ⟨a, b, c⟩
  rcases v with ⟨x, y, z⟩
  simp only [SameUnorderedTriple] at h
  simp only [tripleSum]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private theorem fin4_min_max (b : Fin 4 → Int) (hb : ∀ i j : Fin 4, b i = b j → i = j) :
    ∃ (iMin iMax iMid1 iMid2 : Fin 4),
      iMin ≠ iMax ∧ iMin ≠ iMid1 ∧ iMin ≠ iMid2 ∧
      iMax ≠ iMid1 ∧ iMax ≠ iMid2 ∧ iMid1 ≠ iMid2 ∧
      b iMin < b iMid1 ∧ b iMid1 < b iMid2 ∧ b iMid2 < b iMax := by
  have hne : ∀ i j : Fin 4, i ≠ j → b i ≠ b j := fun i j hij h => hij (hb i j h)
  have h01 : b 0 ≠ b 1 := hne 0 1 (by decide)
  have h02 : b 0 ≠ b 2 := hne 0 2 (by decide)
  have h03 : b 0 ≠ b 3 := hne 0 3 (by decide)
  have h12 : b 1 ≠ b 2 := hne 1 2 (by decide)
  have h13 : b 1 ≠ b 3 := hne 1 3 (by decide)
  have h23 : b 2 ≠ b 3 := hne 2 3 (by decide)
  rcases dec_em (b 0 < b 1) with c01 | c01
  · rcases dec_em (b 2 < b 3) with c23 | c23
    · rcases dec_em (b 0 < b 2) with c02 | c02
      · rcases dec_em (b 1 < b 3) with c13 | c13
        · rcases dec_em (b 1 < b 2) with c12 | c12
          · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
              c01, c12, c23⟩
          · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
              c02, by omega, c13⟩
        · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
            c02, c23, by omega⟩
      · rcases dec_em (b 1 < b 3) with c13 | c13
        · exact ⟨2, 3, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide,
            by omega, c01, c13⟩
        · rcases dec_em (b 0 < b 3) with c03 | c03
          · exact ⟨2, 1, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, c03, by omega⟩
          · exact ⟨2, 1, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide,
              c23, by omega, c01⟩
    · rcases dec_em (b 0 < b 3) with c03 | c03
      · rcases dec_em (b 1 < b 2) with c12 | c12
        · rcases dec_em (b 1 < b 3) with c13 | c13
          · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
              c01, c13, by omega⟩
          · exact ⟨0, 2, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide,
              c03, by omega, c12⟩
        · exact ⟨0, 1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
            c03, by omega, by omega⟩
      · rcases dec_em (b 1 < b 2) with c12 | c12
        · exact ⟨3, 2, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide,
            by omega, c01, c12⟩
        · rcases dec_em (b 0 < b 2) with c02 | c02
          · exact ⟨3, 1, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, c02, by omega⟩
          · exact ⟨3, 1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, by omega, c01⟩
  · rcases dec_em (b 2 < b 3) with c23 | c23
    · rcases dec_em (b 1 < b 2) with c12 | c12
      · rcases dec_em (b 0 < b 3) with c03 | c03
        · rcases dec_em (b 0 < b 2) with c02 | c02
          · exact ⟨1, 3, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, c02, c23⟩
          · exact ⟨1, 3, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide,
              c12, by omega, c03⟩
        · exact ⟨1, 0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
            c12, c23, by omega⟩
      · rcases dec_em (b 0 < b 3) with c03 | c03
        · exact ⟨2, 3, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide,
            by omega, by omega, c03⟩
        · rcases dec_em (b 1 < b 3) with c13 | c13
          · exact ⟨2, 0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, c13, by omega⟩
          · exact ⟨2, 0, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide,
              c23, by omega, by omega⟩
    · rcases dec_em (b 1 < b 3) with c13 | c13
      · rcases dec_em (b 0 < b 2) with c02 | c02
        · rcases dec_em (b 0 < b 3) with c03 | c03
          · exact ⟨1, 2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, c03, by omega⟩
          · exact ⟨1, 2, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide,
              c13, by omega, c02⟩
        · exact ⟨1, 0, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
            c13, by omega, by omega⟩
      · rcases dec_em (b 0 < b 2) with c02 | c02
        · exact ⟨3, 2, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide,
            by omega, by omega, c02⟩
        · rcases dec_em (b 1 < b 2) with c12 | c12
          · exact ⟨3, 0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, c12, by omega⟩
          · exact ⟨3, 0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
              by omega, by omega, by omega⟩

private theorem ofNat_natAbs_eq (x : Int) :
    Int.ofNat x.natAbs = if 0 ≤ x then x else -x := by
  cases x with
  | ofNat n =>
    have h : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
    simp only [h, ↓reduceIte]
    rfl
  | negSucc n =>
    have h : ¬ (0 ≤ Int.negSucc n) := by omega
    simp only [h, ↓reduceIte]
    rfl

private theorem linear_max_sum_invariant
    (b : Fin 4 → Int) (hb : ∀ i j : Fin 4, b i = b j → i = j) :
    ∃ (M : Int) (i1 i2 : Fin 4),
      i1 ≠ i2 ∧
      tripleMax (wMags ((linearCP3Data b hb).w i1)) = M ∧
      tripleMax (wMags ((linearCP3Data b hb).w i2)) = M ∧
      (∀ k : Fin 4, k ≠ i1 → k ≠ i2 → tripleMax (wMags ((linearCP3Data b hb).w k)) < M) ∧
      tripleSum (wMags ((linearCP3Data b hb).w i1)) +
        tripleSum (wMags ((linearCP3Data b hb).w i2)) = 4 * M := by
  rcases fin4_min_max b hb with
    ⟨iMin, iMax, iMid1, iMid2, h1, h2, h3, h4, h5, h6, hlt1, hlt2, hlt3⟩
  have hmem : ∀ i : Fin 4, i = iMin ∨ i = iMax ∨ i = iMid1 ∨ i = iMid2 := by
    intro i
    have h1v : iMin.val ≠ iMax.val := fun h => h1 (Fin.ext h)
    have h2v : iMin.val ≠ iMid1.val := fun h => h2 (Fin.ext h)
    have h3v : iMin.val ≠ iMid2.val := fun h => h3 (Fin.ext h)
    have h4v : iMax.val ≠ iMid1.val := fun h => h4 (Fin.ext h)
    have h5v : iMax.val ≠ iMid2.val := fun h => h5 (Fin.ext h)
    have h6v : iMid1.val ≠ iMid2.val := fun h => h6 (Fin.ext h)
    have hv : i.val = iMin.val ∨ i.val = iMax.val ∨ i.val = iMid1.val ∨ i.val = iMid2.val := by
      have := i.isLt; have := iMin.isLt; have := iMax.isLt
      have := iMid1.isLt; have := iMid2.isLt; omega
    rcases hv with h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; exact Fin.ext h
  have hstep : ∀ i : Fin 4, b iMin ≤ b i ∧ b i ≤ b iMax := by
    intro i
    rcases hmem i with rfl | rfl | rfl | rfl <;> omega
  have hlo0 := (hstep 0).1; have hlo1 := (hstep 1).1; have hlo2 := (hstep 2).1; have hlo3 := (hstep 3).1
  have hhi0 := (hstep 0).2; have hhi1 := (hstep 1).2; have hhi2 := (hstep 2).2; have hhi3 := (hstep 3).2
  refine ⟨b iMax - b iMin, iMin, iMax, h1, ?_, ?_, ?_, ?_⟩
  · match iMin, iMax with
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only [tripleMax, wMags, linearCP3Data, ofNat_natAbs_eq]; omega
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl h1
  · match iMin, iMax with
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only [tripleMax, wMags, linearCP3Data, ofNat_natAbs_eq]; omega
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl h1
  · intro k hk1 hk2
    have hstrict : b iMin < b k ∧ b k < b iMax := by
      rcases hmem k with rfl | rfl | rfl | rfl
      · exact absurd rfl hk1
      · exact absurd rfl hk2
      · omega
      · omega
    match k with
    | 0 | 1 | 2 | 3 =>
      simp only [tripleMax, wMags, linearCP3Data, ofNat_natAbs_eq]; omega
  · match iMin, iMax with
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only [tripleSum, wMags, linearCP3Data, ofNat_natAbs_eq]; omega
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl h1

private theorem petrieFamily1_smooth_and_nonlin (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (petrieFamily1 p q hp hq).IsSmoothCP3 ∧ ¬ (petrieFamily1 p q hp hq).IsLinearSmooth := by
  have hpq : 4 ≤ p * q := by
    have h1 : 2 * 2 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
    omega
  have hpq_gt_p : p < p * q := by
    have h1 : p * 2 ≤ p * q := Int.mul_le_mul_of_nonneg_left hq (by omega)
    omega
  have hpq_gt_q : q < p * q := by
    have h1 : 2 * q ≤ p * q := Int.mul_le_mul_of_nonneg_right hp (by omega)
    omega
  let D := petrieFamily1 p q hp hq
  have he : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i := by
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [D, petrieFamily1, WeightTriple.euler, CP3FixedData.cohomEuler]; grind
  constructor
  · refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := abbvNum_poly_deg3 D he (fun _ => 1) 1 0 0 0 (fun _ => by grind)
      simpa using h
    · have h := abbvNum_poly_deg3 D he (fun i => D.a i) 0 1 0 0 (fun _ => by grind)
      simpa using h
    · have h := abbvNum_poly_deg3 D he (fun i => D.a i * D.a i) 0 0 1 0 (fun _ => by grind)
      simpa using h
    · have h := abbvNum_poly_deg3 D he (fun i => D.a i * D.a i * D.a i) 0 0 0 1 (fun _ => by grind)
      simpa using h
    · have hp1 : ∀ i : Fin 4, (D.w i).p1 =
          (p * p + q * q + (p * q + 1) * (p * q + 1)) +
          (-4 * (p * q + 1)) * D.a i + 4 * (D.a i * D.a i) +
          0 * (D.a i * D.a i * D.a i) := by
        intro i
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [D, petrieFamily1, WeightTriple.p1]; grind
      have h := abbvNum_poly_deg3 D he (fun i => (D.w i).p1)
        (p * p + q * q + (p * q + 1) * (p * q + 1)) (-4 * (p * q + 1)) 4 0 hp1
      simpa using h
    · have hp1 : ∀ i : Fin 4, D.a i * (D.w i).p1 =
          0 + (p * p + q * q + (p * q + 1) * (p * q + 1)) * D.a i +
          (-4 * (p * q + 1)) * (D.a i * D.a i) + 4 * (D.a i * D.a i * D.a i) := by
        intro i
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [D, petrieFamily1, WeightTriple.p1]; grind
      have h := abbvNum_poly_deg3 D he (fun i => D.a i * (D.w i).p1)
        0 (p * p + q * q + (p * q + 1) * (p * q + 1)) (-4 * (p * q + 1)) 4 hp1
      simpa using h
    · intro t
      have he0 : 0 < p * q * (p * q + 1) := Int.mul_pos (by omega) (by omega)
      have he1 : ¬ (0 < -p * q * (p * q - 1)) := by
        have hpos : 0 < p * q * (p * q - 1) := Int.mul_pos (by omega) (by omega)
        have heq : -p * q * (p * q - 1) = -(p * q * (p * q - 1)) := by grind
        omega
      have he2 : 0 < -p * -q * (p * q - 1) := by
        have hpos : 0 < p * q * (p * q - 1) := Int.mul_pos (by omega) (by omega)
        have heq : -p * -q * (p * q - 1) = p * q * (p * q - 1) := by grind
        omega
      have he3 : ¬ (0 < -p * -q * -(p * q + 1)) := by
        have heq : -p * -q * -(p * q + 1) = -(p * q * (p * q + 1)) := by grind
        omega
      simp only [CP3FixedData.gsigCleared, petrieFamily1, WeightTriple.gsigNum,
        WeightTriple.gsigDen, WeightTriple.euler, intSign, he0, he1, he2, he3,
        Int.natAbs_neg, ↓reduceIte]
      grind
  · rintro ⟨b, hb, perm, hperm, hmags⟩
    rcases linear_max_sum_invariant b hb with ⟨M, i1, i2, hi12, hM1, hM2, hMlt, hSum⟩
    have hm0 : tripleMax (wMags ((linearCP3Data b hb).w (perm 0))) = p * q + 1 := by
      simp only [wMags]; rw [← sameUnordered_max (hmags 0)]
      simp only [tripleMax, petrieFamily1, ofNat_natAbs_eq]; omega
    have hm1 : tripleMax (wMags ((linearCP3Data b hb).w (perm 1))) = p * q - 1 := by
      simp only [wMags]; rw [← sameUnordered_max (hmags 1)]
      simp only [tripleMax, petrieFamily1, ofNat_natAbs_eq]; omega
    have hm2 : tripleMax (wMags ((linearCP3Data b hb).w (perm 2))) = p * q - 1 := by
      simp only [wMags]; rw [← sameUnordered_max (hmags 2)]
      simp only [tripleMax, petrieFamily1, ofNat_natAbs_eq]; omega
    have hm3 : tripleMax (wMags ((linearCP3Data b hb).w (perm 3))) = p * q + 1 := by
      simp only [wMags]; rw [← sameUnordered_max (hmags 3)]
      simp only [tripleMax, petrieFamily1, ofNat_natAbs_eq]; omega
    have hM_le : ∀ j : Fin 4, tripleMax (wMags ((linearCP3Data b hb).w j)) ≤ M := by
      intro j
      rcases dec_em (j = i1) with hj1 | hj1
      · subst hj1; omega
      · rcases dec_em (j = i2) with hj2 | hj2
        · subst hj2; omega
        · exact Int.le_of_lt (hMlt j hj1 hj2)
    have hM_ge : p * q + 1 ≤ M := by rw [← hm0]; exact hM_le (perm 0)
    have hne1 : perm 1 ≠ i1 ∧ perm 1 ≠ i2 := by
      constructor
      · intro h; rw [h, hM1] at hm1; omega
      · intro h; rw [h, hM2] at hm1; omega
    have hne2 : perm 2 ≠ i1 ∧ perm 2 ≠ i2 := by
      constructor
      · intro h; rw [h, hM1] at hm2; omega
      · intro h; rw [h, hM2] at hm2; omega
    have h03_eq : (perm 0 = i1 ∧ perm 3 = i2) ∨ (perm 0 = i2 ∧ perm 3 = i1) := by
      have hp01 : (perm 0).val ≠ (perm 1).val := fun h => absurd (hperm 0 1 (Fin.ext h)) (by decide)
      have hp02 : (perm 0).val ≠ (perm 2).val := fun h => absurd (hperm 0 2 (Fin.ext h)) (by decide)
      have hp03 : (perm 0).val ≠ (perm 3).val := fun h => absurd (hperm 0 3 (Fin.ext h)) (by decide)
      have hp12 : (perm 1).val ≠ (perm 2).val := fun h => absurd (hperm 1 2 (Fin.ext h)) (by decide)
      have hp13 : (perm 1).val ≠ (perm 3).val := fun h => absurd (hperm 1 3 (Fin.ext h)) (by decide)
      have hp23 : (perm 2).val ≠ (perm 3).val := fun h => absurd (hperm 2 3 (Fin.ext h)) (by decide)
      have hu12 : i1.val ≠ i2.val := fun h => hi12 (Fin.ext h)
      have hn11 : (perm 1).val ≠ i1.val := fun h => hne1.1 (Fin.ext h)
      have hn12 : (perm 1).val ≠ i2.val := fun h => hne1.2 (Fin.ext h)
      have hn21 : (perm 2).val ≠ i1.val := fun h => hne2.1 (Fin.ext h)
      have hn22 : (perm 2).val ≠ i2.val := fun h => hne2.2 (Fin.ext h)
      have hlt0 := (perm 0).isLt; have hlt1 := (perm 1).isLt
      have hlt2 := (perm 2).isLt; have hlt3 := (perm 3).isLt
      have hlti1 := i1.isLt; have hlti2 := i2.isLt
      have hval : ((perm 0).val = i1.val ∧ (perm 3).val = i2.val) ∨
                  ((perm 0).val = i2.val ∧ (perm 3).val = i1.val) := by omega
      rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨Fin.ext ha, Fin.ext hb⟩
      · right; exact ⟨Fin.ext ha, Fin.ext hb⟩
    have hMeq : M = p * q + 1 := by
      rcases h03_eq with ⟨h0, _⟩ | ⟨h0, _⟩
      · rw [h0, hM1] at hm0; exact hm0
      · rw [h0, hM2] at hm0; exact hm0
    have hs0 : tripleSum (wMags ((linearCP3Data b hb).w (perm 0))) = p + q + p * q + 1 := by
      simp only [wMags]; rw [← sameUnordered_sum (hmags 0)]
      simp only [tripleSum, petrieFamily1, ofNat_natAbs_eq]; omega
    have hs3 : tripleSum (wMags ((linearCP3Data b hb).w (perm 3))) = p + q + p * q + 1 := by
      simp only [wMags]; rw [← sameUnordered_sum (hmags 3)]
      simp only [tripleSum, petrieFamily1, ofNat_natAbs_eq]; omega
    have htot : 2 * (p + q + p * q + 1) = 4 * (p * q + 1) := by
      rcases h03_eq with ⟨h0, h3⟩ | ⟨h0, h3⟩
      · rw [h0] at hs0; rw [h3] at hs3; rw [hMeq] at hSum; omega
      · rw [h0] at hs0; rw [h3] at hs3; rw [hMeq] at hSum; omega
    have hprod : 1 ≤ (p - 1) * (q - 1) := by
      have h1 : 1 * 1 ≤ (p - 1) * (q - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    have hzero : (p - 1) * (q - 1) = 0 := by grind
    omega

private theorem petrieFamily2_smooth_and_nonlin (p q : Int) (hp : 2 ≤ p) (hpq : p < q) :
    (petrieFamily2 p q hp hpq).IsSmoothCP3 ∧ ¬ (petrieFamily2 p q hp hpq).IsLinearSmooth := by
  have hq : 3 ≤ q := by omega
  have hmul : 6 ≤ p * q := by
    have h1 : 2 * 3 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
    omega
  have hpq_gt_sum : p + q < p * q := by
    have h1 : 1 * 2 ≤ (p - 1) * (q - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2 : (p - 1) * (q - 1) = p * q - p - q + 1 := by grind
    omega
  let D := petrieFamily2 p q hp hpq
  have he : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i := by
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [D, petrieFamily2, WeightTriple.euler, CP3FixedData.cohomEuler]; grind
  constructor
  · refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := abbvNum_poly_deg3 D he (fun _ => 1) 1 0 0 0 (fun _ => by grind)
      simpa using h
    · have h := abbvNum_poly_deg3 D he (fun i => D.a i) 0 1 0 0 (fun _ => by grind)
      simpa using h
    · have h := abbvNum_poly_deg3 D he (fun i => D.a i * D.a i) 0 0 1 0 (fun _ => by grind)
      simpa using h
    · have h := abbvNum_poly_deg3 D he (fun i => D.a i * D.a i * D.a i) 0 0 0 1 (fun _ => by grind)
      simpa using h
    · have hp1 : ∀ i : Fin 4, (D.w i).p1 =
          (1 + (p * q) * (p * q) + (p + q) * (p + q)) +
          (-4 * (p + q)) * D.a i + 4 * (D.a i * D.a i) +
          0 * (D.a i * D.a i * D.a i) := by
        intro i
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [D, petrieFamily2, WeightTriple.p1]; grind
      have h := abbvNum_poly_deg3 D he (fun i => (D.w i).p1)
        (1 + (p * q) * (p * q) + (p + q) * (p + q)) (-4 * (p + q)) 4 0 hp1
      simpa using h
    · have hp1 : ∀ i : Fin 4, D.a i * (D.w i).p1 =
          0 + (1 + (p * q) * (p * q) + (p + q) * (p + q)) * D.a i +
          (-4 * (p + q)) * (D.a i * D.a i) + 4 * (D.a i * D.a i * D.a i) := by
        intro i
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [D, petrieFamily2, WeightTriple.p1]; grind
      have h := abbvNum_poly_deg3 D he (fun i => D.a i * (D.w i).p1)
        0 (1 + (p * q) * (p * q) + (p + q) * (p + q)) (-4 * (p + q)) 4 hp1
      simpa using h
    · intro t
      have he0 : 0 < 1 * (p * q) * (p + q) := Int.mul_pos (by omega) (by omega)
      have he1 : ¬ (0 < -1 * (p * q) * (q - p)) := by
        have hpos : 0 < p * q * (q - p) := Int.mul_pos (by omega) (by omega)
        have heq : -1 * (p * q) * (q - p) = -(p * q * (q - p)) := by grind
        omega
      have he2 : 0 < -1 * -(p * q) * (q - p) := by
        have hpos : 0 < p * q * (q - p) := Int.mul_pos (by omega) (by omega)
        have heq : -1 * -(p * q) * (q - p) = p * q * (q - p) := by grind
        omega
      have he3 : ¬ (0 < -1 * -(p * q) * -(p + q)) := by
        have hpos : 0 < p * q * (p + q) := Int.mul_pos (by omega) (by omega)
        have heq : -1 * -(p * q) * -(p + q) = -(p * q * (p + q)) := by grind
        omega
      simp only [CP3FixedData.gsigCleared, petrieFamily2, WeightTriple.gsigNum,
        WeightTriple.gsigDen, WeightTriple.euler, intSign, he0, he1, he2, he3,
        Int.natAbs_neg, ↓reduceIte]
      grind
  · rintro ⟨b, hb, perm, hperm, hmags⟩
    rcases linear_max_sum_invariant b hb with ⟨M, i1, i2, hi12, hM1, _, hMlt, _⟩
    have hm : ∀ i : Fin 4, tripleMax (wMags ((linearCP3Data b hb).w (perm i))) = p * q := by
      intro i
      simp only [wMags]; rw [← sameUnordered_max (hmags i)]
      match i with
      | 0 | 1 | 2 | 3 =>
        simp only [tripleMax, petrieFamily2, ofNat_natAbs_eq]; omega
    have hsurj : ∀ j : Fin 4, ∃ i : Fin 4, perm i = j := by
      intro j
      have hp01 : (perm 0).val ≠ (perm 1).val := fun h => absurd (hperm 0 1 (Fin.ext h)) (by decide)
      have hp02 : (perm 0).val ≠ (perm 2).val := fun h => absurd (hperm 0 2 (Fin.ext h)) (by decide)
      have hp03 : (perm 0).val ≠ (perm 3).val := fun h => absurd (hperm 0 3 (Fin.ext h)) (by decide)
      have hp12 : (perm 1).val ≠ (perm 2).val := fun h => absurd (hperm 1 2 (Fin.ext h)) (by decide)
      have hp13 : (perm 1).val ≠ (perm 3).val := fun h => absurd (hperm 1 3 (Fin.ext h)) (by decide)
      have hp23 : (perm 2).val ≠ (perm 3).val := fun h => absurd (hperm 2 3 (Fin.ext h)) (by decide)
      rcases dec_em (perm 0 = j) with h0 | h0
      · exact ⟨0, h0⟩
      · rcases dec_em (perm 1 = j) with h1 | h1
        · exact ⟨1, h1⟩
        · rcases dec_em (perm 2 = j) with h2 | h2
          · exact ⟨2, h2⟩
          · refine ⟨3, Fin.ext ?_⟩
            have hlt0 := (perm 0).isLt; have hlt1 := (perm 1).isLt
            have hlt2 := (perm 2).isLt; have hlt3 := (perm 3).isLt
            have hltj := j.isLt
            have h0v : (perm 0).val ≠ j.val := fun h => h0 (Fin.ext h)
            have h1v : (perm 1).val ≠ j.val := fun h => h1 (Fin.ext h)
            have h2v : (perm 2).val ≠ j.val := fun h => h2 (Fin.ext h)
            omega
    rcases hsurj i1 with ⟨k1, hk1⟩
    have hMeq : M = p * q := by rw [← hM1, ← hk1, hm k1]
    have hother : ∃ j : Fin 4, j ≠ i1 ∧ j ≠ i2 := by
      rcases dec_em ((0 : Fin 4) ≠ i1 ∧ (0 : Fin 4) ≠ i2) with h0 | h0
      · exact ⟨0, h0.1, h0.2⟩
      · rcases dec_em ((1 : Fin 4) ≠ i1 ∧ (1 : Fin 4) ≠ i2) with h1 | h1
        · exact ⟨1, h1.1, h1.2⟩
        · have h0' : i1.val = 0 ∨ i2.val = 0 := by
            rcases dec_em ((0 : Fin 4) = i1) with ha | ha
            · left; exact (congrArg Fin.val ha).symm
            · rcases dec_em ((0 : Fin 4) = i2) with hb | hb
              · right; exact (congrArg Fin.val hb).symm
              · exact absurd ⟨ha, hb⟩ h0
          have h1' : i1.val = 1 ∨ i2.val = 1 := by
            rcases dec_em ((1 : Fin 4) = i1) with ha | ha
            · left; exact (congrArg Fin.val ha).symm
            · rcases dec_em ((1 : Fin 4) = i2) with hb | hb
              · right; exact (congrArg Fin.val hb).symm
              · exact absurd ⟨ha, hb⟩ h1
          refine ⟨2, ?_, ?_⟩
          · intro h; have h2' := congrArg Fin.val h; have hi12' : i1.val ≠ i2.val := fun e => hi12 (Fin.ext e); omega
          · intro h; have h2' := congrArg Fin.val h; have hi12' : i1.val ≠ i2.val := fun e => hi12 (Fin.ext e); omega
    rcases hother with ⟨j, hj1, hj2⟩
    rcases hsurj j with ⟨kj, hkj⟩
    have hlt := hMlt j hj1 hj2
    rw [← hkj, hm kj, hMeq] at hlt
    omega

private theorem orientedLift_aligned {a b c x y z : Int}
    (hprod_ne : a * b * c ≠ 0)
    (h1 : Int.ofNat a.natAbs = Int.ofNat x.natAbs)
    (h2 : Int.ofNat b.natAbs = Int.ofNat y.natAbs)
    (h3 : Int.ofNat c.natAbs = Int.ofNat z.natAbs)
    (he : x * y * z = a * b * c) :
    x + y + z = a + b + c ∨
    x + y + z = -a - b + c ∨
    x + y + z = -a + b - c ∨
    x + y + z = a - b - c := by
  rw [ofNat_natAbs_eq, ofNat_natAbs_eq] at h1 h2 h3
  have e1 : x = a ∨ x = -a := by omega
  have e2 : y = b ∨ y = -b := by omega
  have e3 : z = c ∨ z = -c := by omega
  rcases e1 with hx | hx <;> rcases e2 with hy | hy <;> rcases e3 with hz | hz <;>
    rw [hx, hy, hz] at he ⊢
  · left; omega
  · exfalso
    have hneg : a * b * -c = -(a * b * c) := by grind
    omega
  · exfalso
    have hneg : a * -b * c = -(a * b * c) := by grind
    omega
  · right; right; right; omega
  · exfalso
    have hneg : -a * b * c = -(a * b * c) := by grind
    omega
  · right; right; left; omega
  · right; left; omega
  · exfalso
    have hneg : -a * -b * -c = -(a * b * c) := by grind
    omega

private theorem orientedLift_c1_cases {u v : WeightTriple} (h : u.IsOrientedLift v) :
    v.c1 = u.w1 + u.w2 + u.w3 ∨
    v.c1 = -u.w1 - u.w2 + u.w3 ∨
    v.c1 = -u.w1 + u.w2 - u.w3 ∨
    v.c1 = u.w1 - u.w2 - u.w3 := by
  rcases h with ⟨hmags, heuler⟩
  have hne : u.w1 * u.w2 * u.w3 ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero u.hw1 u.hw2) u.hw3
  simp only [WeightTriple.SameMags, SameUnorderedTriple] at hmags
  simp only [WeightTriple.c1, WeightTriple.euler] at heuler ⊢
  rcases hmags with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact orientedLift_aligned hne h1 h2 h3 heuler
  · have hAl := orientedLift_aligned hne h1 h2 h3 (by grind)
    rcases hAl with hAl | hAl | hAl | hAl <;> omega
  · have hAl := orientedLift_aligned hne h1 h2 h3 (by grind)
    rcases hAl with hAl | hAl | hAl | hAl <;> omega
  · have hAl := orientedLift_aligned hne h1 h2 h3 (by grind)
    rcases hAl with hAl | hAl | hAl | hAl <;> omega
  · have hAl := orientedLift_aligned hne h1 h2 h3 (by grind)
    rcases hAl with hAl | hAl | hAl | hAl <;> omega
  · have hAl := orientedLift_aligned hne h1 h2 h3 (by grind)
    rcases hAl with hAl | hAl | hAl | hAl <;> omega

private theorem petrieFamily1_no_lift (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ (petrieFamily1 p q hp hq).HasStandardAlmostComplexLift := by
  rintro ⟨wLift, hLift, lam, hC1⟩
  have h0 := orientedLift_c1_cases (hLift 0)
  have h3 := orientedLift_c1_cases (hLift 3)
  simp only [petrieFamily1] at h0 h3
  have hbound0 : -(p + q + p * q + 1) ≤ (wLift 0).c1 ∧ (wLift 0).c1 ≤ p + q + p * q + 1 := by
    have hpq : 4 ≤ p * q := by
      have h1 : 2 * 2 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
      omega
    rcases h0 with h | h | h | h <;> omega
  have hbound3 : -(p + q + p * q + 1) ≤ (wLift 3).c1 ∧ (wLift 3).c1 ≤ p + q + p * q + 1 := by
    have hpq : 4 ≤ p * q := by
      have h1 : 2 * 2 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
      omega
    rcases h3 with h | h | h | h <;> omega
  have hprod : 1 ≤ (p - 1) * (q - 1) := by
    have h1 : 1 * 1 ≤ (p - 1) * (q - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hprod_eq : (p - 1) * (q - 1) = p * q - p - q + 1 := by grind
  rcases hC1 with hc | hc
  · have hc0 := hc 0; have hc3 := hc 3
    simp only [petrieFamily1] at hc0 hc3
    omega
  · have hc0 := hc 0; have hc3 := hc 3
    simp only [petrieFamily1] at hc0 hc3
    omega

private theorem petrieFamily2_no_lift_pos (p q : Int) (hp : 2 ≤ p) (hpq : p < q)
    (s0 s1 s2 s3 : Int)
    (hs0 : s0 = 1 + p * q + (p + q) ∨ s0 = -1 - p * q + (p + q) ∨
           s0 = -1 + p * q - (p + q) ∨ s0 = 1 - p * q - (p + q))
    (hs1 : s1 = -1 + p * q + (q - p) ∨ s1 = 1 - p * q + (q - p) ∨
           s1 = 1 + p * q - (q - p) ∨ s1 = -1 - p * q - (q - p))
    (hs2 : s2 = -1 - p * q + (q - p) ∨ s2 = 1 + p * q + (q - p) ∨
           s2 = 1 - p * q - (q - p) ∨ s2 = -1 + p * q - (q - p))
    (hs3 : s3 = -1 - p * q - (p + q) ∨ s3 = 1 + p * q - (p + q) ∨
           s3 = 1 - p * q + (p + q) ∨ s3 = -1 + p * q + (p + q))
    (h01 : s0 - s1 = 4 * p) (h02 : s0 - s2 = 4 * q) (h03 : s0 - s3 = 4 * (p + q)) :
    False := by
  have hq : 3 ≤ q := by omega
  have hmul : 6 ≤ p * q := by
    have h1 : 2 * 3 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
    omega
  have hprod1 : 2 ≤ (p - 1) * (q - 1) := by
    have h1 : 1 * 2 ≤ (p - 1) * (q - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hprod1_eq : (p - 1) * (q - 1) = p * q - p - q + 1 := by grind
  have hcase2 : p * q = 2 * (p + q) → p = 3 ∧ q = 6 := by
    intro h
    have hf : (p - 2) * (q - 2) = 4 := by grind
    have hp_gt : 3 ≤ p := by
      rcases dec_em (3 ≤ p) with h3 | h3
      · exact h3
      · have hp2 : p = 2 := by omega
        subst hp2; omega
    have hp_lt : p ≤ 3 := by
      rcases dec_em (p ≤ 3) with h3 | h3
      · exact h3
      · have h1 : 2 * 3 ≤ (p - 2) * (q - 2) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
    have hp3 : p = 3 := by omega
    subst hp3
    exact ⟨rfl, by omega⟩
  have hcase3 : p * q = 3 * (p + q) + 1 → (p = 4 ∧ q = 13) ∨ (p = 5 ∧ q = 8) := by
    intro h
    have hf : (p - 3) * (q - 3) = 10 := by grind
    have hp_gt : 4 ≤ p := by
      rcases dec_em (4 ≤ p) with h4 | h4
      · exact h4
      · have hcases : p = 2 ∨ p = 3 := by omega
        rcases hcases with rfl | rfl <;> omega
    have hp_le : p ≤ 5 := by
      rcases dec_em (p ≤ 5) with h5 | h5
      · exact h5
      · have h1 : 3 * 4 ≤ (p - 3) * (q - 3) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
    have hcases : p = 4 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  rcases hs0 with rfl | rfl | rfl | rfl
  · rcases hs3 with rfl | rfl | rfl | rfl
    · omega
    · omega
    · have ⟨hp3, hq6⟩ := hcase2 (by omega)
      subst hp3; subst hq6
      rcases hs2 with rfl | rfl | rfl | rfl <;> omega
    · omega
  · rcases hs3 with rfl | rfl | rfl | rfl <;> omega
  · rcases hs3 with rfl | rfl | rfl | rfl
    · have ⟨hp3, hq6⟩ := hcase2 (by omega)
      subst hp3; subst hq6
      rcases hs2 with rfl | rfl | rfl | rfl <;> omega
    · omega
    · rcases hcase3 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rcases hs1 with rfl | rfl | rfl | rfl <;> omega
    · omega
  · rcases hs3 with rfl | rfl | rfl | rfl <;> omega

private theorem petrieFamily2_no_lift_neg (p q : Int) (hp : 2 ≤ p) (hpq : p < q)
    (s0 s1 s2 s3 : Int)
    (hs0 : s0 = 1 + p * q + (p + q) ∨ s0 = -1 - p * q + (p + q) ∨
           s0 = -1 + p * q - (p + q) ∨ s0 = 1 - p * q - (p + q))
    (hs1 : s1 = -1 + p * q + (q - p) ∨ s1 = 1 - p * q + (q - p) ∨
           s1 = 1 + p * q - (q - p) ∨ s1 = -1 - p * q - (q - p))
    (hs2 : s2 = -1 - p * q + (q - p) ∨ s2 = 1 + p * q + (q - p) ∨
           s2 = 1 - p * q - (q - p) ∨ s2 = -1 + p * q - (q - p))
    (hs3 : s3 = -1 - p * q - (p + q) ∨ s3 = 1 + p * q - (p + q) ∨
           s3 = 1 - p * q + (p + q) ∨ s3 = -1 + p * q + (p + q))
    (h10 : s1 - s0 = 4 * p) (h20 : s2 - s0 = 4 * q) (h30 : s3 - s0 = 4 * (p + q)) :
    False := by
  have hq : 3 ≤ q := by omega
  have hmul : 6 ≤ p * q := by
    have h1 : 2 * 3 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
    omega
  have hprod1 : 2 ≤ (p - 1) * (q - 1) := by
    have h1 : 1 * 2 ≤ (p - 1) * (q - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hprod1_eq : (p - 1) * (q - 1) = p * q - p - q + 1 := by grind
  have hcase1 : p * q = p + q + 1 → p = 2 ∧ q = 3 := by
    intro h
    have hf : (p - 1) * (q - 1) = 2 := by grind
    have hp_le : p ≤ 2 := by
      rcases dec_em (p ≤ 2) with h2 | h2
      · exact h2
      · have h1 : 2 * 3 ≤ (p - 1) * (q - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
    have hp2 : p = 2 := by omega
    subst hp2
    exact ⟨rfl, by omega⟩
  have hcase2 : p * q = 2 * (p + q) → p = 3 ∧ q = 6 := by
    intro h
    have hf : (p - 2) * (q - 2) = 4 := by grind
    have hp_gt : 3 ≤ p := by
      rcases dec_em (3 ≤ p) with h3 | h3
      · exact h3
      · have hp2 : p = 2 := by omega
        subst hp2; omega
    have hp_lt : p ≤ 3 := by
      rcases dec_em (p ≤ 3) with h3 | h3
      · exact h3
      · have h1 : 2 * 3 ≤ (p - 2) * (q - 2) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
    have hp3 : p = 3 := by omega
    subst hp3
    exact ⟨rfl, by omega⟩
  have hcase3 : p * q = 3 * (p + q) - 1 → (p = 4 ∧ q = 11) ∨ (p = 5 ∧ q = 7) := by
    intro h
    have hf : (p - 3) * (q - 3) = 8 := by grind
    have hp_gt : 4 ≤ p := by
      rcases dec_em (4 ≤ p) with h4 | h4
      · exact h4
      · have hcases : p = 2 ∨ p = 3 := by omega
        rcases hcases with rfl | rfl <;> omega
    have hp_le : p ≤ 5 := by
      rcases dec_em (p ≤ 5) with h5 | h5
      · exact h5
      · have h1 : 3 * 4 ≤ (p - 3) * (q - 3) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
    have hcases : p = 4 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  rcases hs0 with rfl | rfl | rfl | rfl
  · rcases hs3 with rfl | rfl | rfl | rfl <;> omega
  · rcases hs3 with rfl | rfl | rfl | rfl
    · omega
    · rcases hcase3 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rcases hs1 with rfl | rfl | rfl | rfl <;> omega
    · omega
    · have ⟨hp3, hq6⟩ := hcase2 (by omega)
      subst hp3; subst hq6
      rcases hs1 with rfl | rfl | rfl | rfl <;> omega
  · rcases hs3 with rfl | rfl | rfl | rfl <;> omega
  · rcases hs3 with rfl | rfl | rfl | rfl
    · omega
    · have ⟨hp3, hq6⟩ := hcase2 (by omega)
      subst hp3; subst hq6
      rcases hs2 with rfl | rfl | rfl | rfl <;> omega
    · omega
    · have ⟨hp2, hq3⟩ := hcase1 (by omega)
      subst hp2; subst hq3
      rcases hs1 with rfl | rfl | rfl | rfl <;> omega

private theorem petrieFamily2_no_lift (p q : Int) (hp : 2 ≤ p) (hpq : p < q) :
    ¬ (petrieFamily2 p q hp hpq).HasStandardAlmostComplexLift := by
  rintro ⟨wLift, hLift, lam, hC1⟩
  have h0 := orientedLift_c1_cases (hLift 0)
  have h1 := orientedLift_c1_cases (hLift 1)
  have h2 := orientedLift_c1_cases (hLift 2)
  have h3 := orientedLift_c1_cases (hLift 3)
  simp only [petrieFamily2] at h0 h1 h2 h3
  rcases hC1 with hc | hc
  · have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
    simp only [petrieFamily2] at hc0 hc1 hc2 hc3
    exact petrieFamily2_no_lift_pos p q hp hpq
      (wLift 0).c1 (wLift 1).c1 (wLift 2).c1 (wLift 3).c1
      (by rcases h0 with h | h | h | h <;> omega)
      (by rcases h1 with h | h | h | h <;> omega)
      (by rcases h2 with h | h | h | h <;> omega)
      (by rcases h3 with h | h | h | h <;> omega)
      (by omega) (by omega) (by omega)
  · have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
    simp only [petrieFamily2] at hc0 hc1 hc2 hc3
    exact petrieFamily2_no_lift_neg p q hp hpq
      (wLift 0).c1 (wLift 1).c1 (wLift 2).c1 (wLift 3).c1
      (by rcases h0 with h | h | h | h <;> omega)
      (by rcases h1 with h | h | h | h <;> omega)
      (by rcases h2 with h | h | h | h <;> omega)
      (by rcases h3 with h | h | h | h <;> omega)
      (by omega) (by omega) (by omega)

private theorem wu_todd_characterization (k c2 : Int) (heven : ∃ m : Int, k = 2 * m)
    (hp1 : k * k - 2 * c2 = 4) :
    (∃ td : Int, k * c2 = 24 * td) ∧
    (k * c2 = 24 ↔ k = 4 ∧ c2 = 6 ∧ k * k * k = 64) := by
  rcases heven with ⟨m, rfl⟩
  have hc2 : c2 = 2 * m * m - 2 := by grind
  have hkc2 : 2 * m * c2 = 4 * ((m - 1) * m * (m + 1)) := by rw [hc2]; grind
  constructor
  · have h6 : ∃ q : Int, (m - 1) * m * (m + 1) = 6 * q := by
      let r : Int := m % 6
      let d : Int := m / 6
      have hmd : m = 6 * d + r := by omega
      have hr : 0 ≤ r ∧ r < 6 := by omega
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hcases with h | h | h | h | h | h
      · exact ⟨d * (6 * d - 1) * (6 * d + 1), by rw [hmd, h]; grind⟩
      · exact ⟨d * (6 * d + 1) * (6 * d + 2), by rw [hmd, h]; grind⟩
      · exact ⟨(6 * d + 1) * (3 * d + 1) * (2 * d + 1), by rw [hmd, h]; grind⟩
      · exact ⟨(6 * d + 2) * (2 * d + 1) * (3 * d + 2), by rw [hmd, h]; grind⟩
      · exact ⟨(2 * d + 1) * (3 * d + 2) * (6 * d + 5), by rw [hmd, h]; grind⟩
      · exact ⟨(6 * d + 4) * (6 * d + 5) * (d + 1), by rw [hmd, h]; grind⟩
    rcases h6 with ⟨q, hq⟩
    exact ⟨q, by rw [hkc2, hq]; grind⟩
  · constructor
    · intro h24
      have h6 : (m - 1) * m * (m + 1) = 6 := by omega
      have hm_ge : -1 ≤ m := by
        rcases dec_em (-1 ≤ m) with hge | hge
        · exact hge
        · have h1 : 3 ≤ (-m - 1) * (-m + 1) := by
            have ha : 1 * 3 ≤ (-m - 1) * (-m + 1) :=
              Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
            omega
          have h2 : 6 ≤ (-m) * ((-m - 1) * (-m + 1)) := by
            have ha : 2 * 3 ≤ (-m) * ((-m - 1) * (-m + 1)) :=
              Int.mul_le_mul (by omega) h1 (by omega) (by omega)
            omega
          have h3 : (-m) * ((-m - 1) * (-m + 1)) = -((m - 1) * m * (m + 1)) := by grind
          omega
      have hm_le : m ≤ 2 := by
        rcases dec_em (m ≤ 2) with hle | hle
        · exact hle
        · have h1 : 2 * 3 ≤ (m - 1) * m := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          have h2 : 6 * 4 ≤ ((m - 1) * m) * (m + 1) :=
            Int.mul_le_mul h1 (by omega) (by omega) (by omega)
          omega
      have hcases : m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · refine ⟨by omega, by omega, by omega⟩
    · rintro ⟨hk4, hc2_6, _⟩
      rw [hk4, hc2_6]; rfl

private theorem natAbs_le_of_mul_eq (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (n : Int) (hn : 0 < n) (h : a * b * c = n ∨ a * b * c = -n) :
    -n ≤ a ∧ a ≤ n ∧ -n ≤ b ∧ b ≤ n ∧ -n ≤ c ∧ c ≤ n := by
  have hab : a.natAbs * b.natAbs * c.natAbs = n.natAbs := by
    rcases h with h | h
    · have h1 := congrArg Int.natAbs h
      simpa only [Int.natAbs_mul] using h1
    · have h1 := congrArg Int.natAbs h
      simpa only [Int.natAbs_mul, Int.natAbs_neg] using h1
  have ha1 : 1 ≤ a.natAbs := by omega
  have hb1 : 1 ≤ b.natAbs := by omega
  have hc1 : 1 ≤ c.natAbs := by omega
  have hbc : 1 ≤ b.natAbs * c.natAbs := Nat.mul_le_mul hb1 hc1
  have hac : 1 ≤ a.natAbs * c.natAbs := Nat.mul_le_mul ha1 hc1
  have hab1 : 1 ≤ a.natAbs * b.natAbs := Nat.mul_le_mul ha1 hb1
  have ha_le : a.natAbs ≤ n.natAbs := by
    have : a.natAbs * 1 ≤ a.natAbs * (b.natAbs * c.natAbs) := Nat.mul_le_mul_left _ hbc
    rw [Nat.mul_one, ← Nat.mul_assoc, hab] at this
    exact this
  have hb_le : b.natAbs ≤ n.natAbs := by
    have : b.natAbs * 1 ≤ b.natAbs * (a.natAbs * c.natAbs) := Nat.mul_le_mul_left _ hac
    have heq : b.natAbs * (a.natAbs * c.natAbs) = a.natAbs * b.natAbs * c.natAbs := by
      rw [← Nat.mul_assoc, Nat.mul_comm b.natAbs a.natAbs]
    rw [Nat.mul_one, heq, hab] at this
    exact this
  have hc_le : c.natAbs ≤ n.natAbs := by
    have : 1 * c.natAbs ≤ (a.natAbs * b.natAbs) * c.natAbs := Nat.mul_le_mul_right _ hab1
    rw [Nat.one_mul, hab] at this
    exact this
  omega

private theorem euler_neg2_c1_cases (w : WeightTriple) (h : w.euler = -2) :
    (w.c1 = 2 ∧ SameUnorderedTriple (w.w1, w.w2, w.w3) (-1, 1, 2)) ∨
    w.c1 = 0 ∨ w.c1 = -4 := by
  have hb := natAbs_le_of_mul_eq w.w1 w.w2 w.w3 w.hw1 w.hw2 w.hw3 2 (by omega) (Or.inr h)
  have h1 : w.w1 = -2 ∨ w.w1 = -1 ∨ w.w1 = 1 ∨ w.w1 = 2 := by have := w.hw1; omega
  have h2 : w.w2 = -2 ∨ w.w2 = -1 ∨ w.w2 = 1 ∨ w.w2 = 2 := by have := w.hw2; omega
  simp only [WeightTriple.euler] at h
  simp only [WeightTriple.c1, SameUnorderedTriple]
  rcases h1 with e1 | e1 | e1 | e1 <;>
  rcases h2 with e2 | e2 | e2 | e2 <;>
  · rw [e1, e2] at h ⊢
    omega

private theorem euler_pos2_c1_cases (w : WeightTriple) (h : w.euler = 2) :
    (w.c1 = -2 ∧ SameUnorderedTriple (w.w1, w.w2, w.w3) (-2, -1, 1)) ∨
    w.c1 = 0 ∨ w.c1 = 4 := by
  have hb := natAbs_le_of_mul_eq w.w1 w.w2 w.w3 w.hw1 w.hw2 w.hw3 2 (by omega) (Or.inl h)
  have h1 : w.w1 = -2 ∨ w.w1 = -1 ∨ w.w1 = 1 ∨ w.w1 = 2 := by have := w.hw1; omega
  have h2 : w.w2 = -2 ∨ w.w2 = -1 ∨ w.w2 = 1 ∨ w.w2 = 2 := by have := w.hw2; omega
  simp only [WeightTriple.euler] at h
  simp only [WeightTriple.c1, SameUnorderedTriple]
  rcases h1 with e1 | e1 | e1 | e1 <;>
  rcases h2 with e2 | e2 | e2 | e2 <;>
  · rw [e1, e2] at h ⊢
    omega

private theorem euler_pos6_c1_eq6 (w : WeightTriple) (he : w.euler = 6) (hc : w.c1 = 6) :
    SameUnorderedTriple (w.w1, w.w2, w.w3) (1, 2, 3) := by
  have hb := natAbs_le_of_mul_eq w.w1 w.w2 w.w3 w.hw1 w.hw2 w.hw3 6 (by omega) (Or.inl he)
  have h1 : w.w1 = -6 ∨ w.w1 = -3 ∨ w.w1 = -2 ∨ w.w1 = -1 ∨
            w.w1 = 1 ∨ w.w1 = 2 ∨ w.w1 = 3 ∨ w.w1 = 6 := by
    have := w.hw1
    have hd : w.w1 ∣ 6 := ⟨w.w2 * w.w3, by simp only [WeightTriple.euler] at he; grind⟩
    rcases hd with ⟨q, hq⟩
    have : w.w1 = -6 ∨ w.w1 = -5 ∨ w.w1 = -4 ∨ w.w1 = -3 ∨ w.w1 = -2 ∨ w.w1 = -1 ∨
           w.w1 = 1 ∨ w.w1 = 2 ∨ w.w1 = 3 ∨ w.w1 = 4 ∨ w.w1 = 5 ∨ w.w1 = 6 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (try rw [h] at hq; omega)
  have h2 : w.w2 = -6 ∨ w.w2 = -3 ∨ w.w2 = -2 ∨ w.w2 = -1 ∨
            w.w2 = 1 ∨ w.w2 = 2 ∨ w.w2 = 3 ∨ w.w2 = 6 := by
    have := w.hw2
    have hd : w.w2 ∣ 6 := ⟨w.w1 * w.w3, by simp only [WeightTriple.euler] at he; grind⟩
    rcases hd with ⟨q, hq⟩
    have : w.w2 = -6 ∨ w.w2 = -5 ∨ w.w2 = -4 ∨ w.w2 = -3 ∨ w.w2 = -2 ∨ w.w2 = -1 ∨
           w.w2 = 1 ∨ w.w2 = 2 ∨ w.w2 = 3 ∨ w.w2 = 4 ∨ w.w2 = 5 ∨ w.w2 = 6 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (try rw [h] at hq; omega)
  simp only [WeightTriple.euler] at he
  simp only [WeightTriple.c1] at hc
  simp only [SameUnorderedTriple]
  rcases h1 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 <;>
  rcases h2 with e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2 <;>
  · rw [e1, e2] at he hc ⊢
    omega

private theorem euler_neg6_c1_eq_neg6 (w : WeightTriple) (he : w.euler = -6) (hc : w.c1 = -6) :
    SameUnorderedTriple (w.w1, w.w2, w.w3) (-3, -2, -1) := by
  let wn : WeightTriple := ⟨-w.w1, -w.w2, -w.w3,
    by have := w.hw1; omega, by have := w.hw2; omega, by have := w.hw3; omega⟩
  have hne : wn.euler = 6 := by
    simp only [wn, WeightTriple.euler] at he ⊢; grind
  have hnc : wn.c1 = 6 := by
    simp only [wn, WeightTriple.c1] at hc ⊢; omega
  have h := euler_pos6_c1_eq6 wn hne hnc
  simp only [wn, SameUnorderedTriple] at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

private theorem minimal_weights_rigidity (D : CP3FixedData)
    (ha : D.a = minimalCohomWeights) (hAC : D.IsStandardAlmostComplexCP3) :
    ∀ i : Fin 4, (D.w i).SameSigned (minimalLinearCP3Data.w i) := by
  rcases hAC with ⟨⟨hEuler, _⟩, ⟨lam, hC1⟩, _⟩
  have he0 : (D.w 0).euler = 6 := by
    have h := hEuler 0; simp only [CP3FixedData.cohomEuler, ha, minimalCohomWeights] at h; exact h
  have he1 : (D.w 1).euler = -2 := by
    have h := hEuler 1; simp only [CP3FixedData.cohomEuler, ha, minimalCohomWeights] at h; exact h
  have he2 : (D.w 2).euler = 2 := by
    have h := hEuler 2; simp only [CP3FixedData.cohomEuler, ha, minimalCohomWeights] at h; exact h
  have he3 : (D.w 3).euler = -6 := by
    have h := hEuler 3; simp only [CP3FixedData.cohomEuler, ha, minimalCohomWeights] at h; exact h
  have hc0 : (D.w 0).c1 = lam := by
    have h := hC1 0; simp only [ha, minimalCohomWeights] at h; omega
  have hc1 : (D.w 1).c1 = lam - 4 := by
    have h := hC1 1; simp only [ha, minimalCohomWeights] at h; omega
  have hc2 : (D.w 2).c1 = lam - 8 := by
    have h := hC1 2; simp only [ha, minimalCohomWeights] at h; omega
  have hc3 : (D.w 3).c1 = lam - 12 := by
    have h := hC1 3; simp only [ha, minimalCohomWeights] at h; omega
  have hw1_cases := euler_neg2_c1_cases (D.w 1) he1
  have hw2_cases := euler_pos2_c1_cases (D.w 2) he2
  have hlam : lam = 6 := by
    rcases hw1_cases with ⟨h1, _⟩ | h1 | h1 <;>
    rcases hw2_cases with ⟨h2, _⟩ | h2 | h2 <;> omega
  have hw0 : (D.w 0).SameSigned (minimalLinearCP3Data.w 0) :=
    euler_pos6_c1_eq6 (D.w 0) he0 (by omega)
  have hw1 : (D.w 1).SameSigned (minimalLinearCP3Data.w 1) := by
    rcases hw1_cases with ⟨_, h⟩ | h | h
    · exact h
    · omega
    · omega
  have hw2 : (D.w 2).SameSigned (minimalLinearCP3Data.w 2) := by
    rcases hw2_cases with ⟨_, h⟩ | h | h
    · exact h
    · omega
    · omega
  have hw3 : (D.w 3).SameSigned (minimalLinearCP3Data.w 3) :=
    euler_neg6_c1_eq_neg6 (D.w 3) he3 (by omega)
  intro i
  match i with
  | ⟨0, _⟩ => exact hw0
  | ⟨1, _⟩ => exact hw1
  | ⟨2, _⟩ => exact hw2
  | ⟨3, _⟩ => exact hw3

theorem OMA.solution : type_of% @OMA.S_mo_141731.main := by
  exact ⟨linear_isStandardAlmostComplexCP3,
         petrieFamily1_smooth_and_nonlin,
         petrieFamily2_smooth_and_nonlin,
         ⟨petrieFamily1_no_lift, petrieFamily2_no_lift⟩,
         wu_todd_characterization,
         minimal_weights_rigidity⟩
