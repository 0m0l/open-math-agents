import OMAStatements.S_mo_98322

open Real
open scoped InnerProductSpace

namespace Mo98322Proof

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Part 1: Pure integer 4x4 Gram matrix classification (exact kernel check) -/

private def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private def gram4 (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : Fin 4 → Fin 4 → ℤ
  | 0, 0 => d0  | 0, 1 => g01 | 0, 2 => g02 | 0, 3 => g03
  | 1, 0 => g01 | 1, 1 => d1  | 1, 2 => g12 | 1, 3 => g13
  | 2, 0 => g02 | 2, 1 => g12 | 2, 2 => d2  | 2, 3 => g23
  | 3, 0 => g03 | 3, 1 => g13 | 3, 2 => g23 | 3, 3 => d3

private def a00 (_d0 d1 d2 d3 _g01 _g02 _g03 g12 g13 g23 : ℤ) : ℤ :=
  det3 d1 g12 g13 g12 d2 g23 g13 g23 d3
private def a11 (d0 _d1 d2 d3 _g01 g02 g03 _g12 _g13 g23 : ℤ) : ℤ :=
  det3 d0 g02 g03 g02 d2 g23 g03 g23 d3
private def a22 (d0 d1 _d2 d3 g01 _g02 g03 _g12 g13 _g23 : ℤ) : ℤ :=
  det3 d0 g01 g03 g01 d1 g13 g03 g13 d3
private def a33 (d0 d1 d2 _d3 g01 g02 _g03 g12 _g13 _g23 : ℤ) : ℤ :=
  det3 d0 g01 g02 g01 d1 g12 g02 g12 d2
private def a01 (_d0 _d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  -det3 g01 g12 g13 g02 d2 g23 g03 g23 d3
private def a02 (_d0 d1 _d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  det3 g01 d1 g13 g02 g12 g23 g03 g13 d3
private def a03 (_d0 d1 d2 _d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  -det3 g01 d1 g12 g02 g12 d2 g03 g13 g23
private def a12 (d0 _d1 _d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  -det3 d0 g01 g03 g02 g12 g23 g03 g13 d3
private def a13 (d0 _d1 d2 _d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  det3 d0 g01 g02 g02 g12 d2 g03 g13 g23
private def a23 (d0 d1 _d2 _d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  -det3 d0 g01 g02 g01 d1 g12 g03 g13 g23

private def adj4 (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : Fin 4 → Fin 4 → ℤ
  | 0, 0 => a00 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 0, 1 => a01 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 0, 2 => a02 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 0, 3 => a03 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 1, 0 => a01 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 1, 1 => a11 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 1, 2 => a12 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 1, 3 => a13 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 2, 0 => a02 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 2, 1 => a12 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 2, 2 => a22 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 2, 3 => a23 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 3, 0 => a03 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 3, 1 => a13 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 3, 2 => a23 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  | 3, 3 => a33 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23

private def det4 (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  d0 * a00 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  g01 * a01 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  g02 * a02 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  g03 * a03 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23

private def quadAdjDiag (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : ℤ :=
  d0 * d0 * a00 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  d1 * d1 * a11 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  d2 * d2 * a22 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  d3 * d3 * a33 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
  2 * (d0 * d1 * a01 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
       d0 * d2 * a02 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
       d0 * d3 * a03 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
       d1 * d2 * a12 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
       d1 * d3 * a13 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 +
       d2 * d3 * a23 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)

private def evalQuad (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c0 c1 c2 c3 : ℤ) : ℤ :=
  c0 * c0 * d0 + c1 * c1 * d1 + c2 * c2 * d2 + c3 * c3 * d3 +
  2 * (c0 * c1 * g01 + c0 * c2 * g02 + c0 * c3 * g03 +
       c1 * c2 * g12 + c1 * c3 * g13 + c2 * c3 * g23)

private lemma gram4_mul_adj4 (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) (i j : Fin 4) :
    ∑ k : Fin 4, gram4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i k *
      adj4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 k j =
      if i = j then det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 else 0 := by
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals first
    | (rw [if_pos rfl]
       simp only [Fin.sum_univ_four, gram4, adj4, det4, det3,
         a00, a11, a22, a33, a01, a02, a03, a12, a13, a23]
       try ring)
    | (rw [if_neg (by decide)]
       simp only [Fin.sum_univ_four, gram4, adj4, det3,
         a00, a11, a22, a33, a01, a02, a03, a12, a13, a23]
       try ring)

private def killerList : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-1, -1, 1, 0), (-1, 0, -1, 1), (-1, -1, 0, 1),
   (0, -1, -1, 1), (-1, 1, -1, 1), (-1, 1, -1, 0)]

private def isOneOfSix (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : Bool :=
  (d0 == 4 && d1 == 4 && d2 == 4 && d3 == 4 &&
    ((g01 == 1 && g02 == 2 && g03 == 2 && g12 == 2 && g13 == 2 && g23 == 1) ||
     (g01 == 2 && g02 == 1 && g03 == 2 && g12 == 2 && g13 == 1 && g23 == 2) ||
     (g01 == 2 && g02 == 2 && g03 == 1 && g12 == 1 && g13 == 2 && g23 == 2))) ||
  (d0 == 4 && d1 == 4 && d2 == 4 && d3 == 6 &&
    ((g01 == 1 && g02 == 2 && g03 == 3 && g12 == 2 && g13 == 3 && g23 == 3) ||
     (g01 == 2 && g02 == 1 && g03 == 3 && g12 == 2 && g13 == 3 && g23 == 3) ||
     (g01 == 2 && g02 == 2 && g03 == 3 && g12 == 1 && g13 == 3 && g23 == 3)))

private def killerBad (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c0 c1 c2 c3 : ℤ) : Bool :=
  let nrm := evalQuad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c0 c1 c2 c3
  let cd := c0 * d0 + c1 * d1 + c2 * d2 + c3 * d3
  decide (nrm < 4) || (nrm == 8) || decide (nrm < cd)

private def checkMatrix (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) : Bool :=
  if killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (-1) (-1) 1 0 ||
     killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (-1) 0 (-1) 1 ||
     killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (-1) (-1) 0 1 ||
     killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 0 (-1) (-1) 1 ||
     killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (-1) 1 (-1) 1 ||
     killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (-1) 1 (-1) 0 then true
  else
    let det := det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
    if decide (det ≤ 0) then true
    else
      let qd := quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
      if decide (8 * det ≤ qd) then true
      else isOneOfSix d0 d1 d2 d3 g01 g02 g03 g12 g13 g23

private def allNatRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f lo && allNatRange (lo + 1) n f

private lemma allNatRange_spec (lo n : ℕ) (f : ℕ → Bool)
    (h : allNatRange lo n f = true) (x : ℕ) (hlo : lo ≤ x) (hhi : x < lo + n) :
    f x = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [allNatRange, Bool.and_eq_true] at h
    by_cases hx : x = lo
    · rw [hx]; exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private lemma allNatRange_bounds (hi r : ℕ) (f : ℕ → Bool)
    (h : allNatRange (hi - r) (hi - (hi - r) + 1) f = true) (x : ℕ)
    (hle : x ≤ hi) (hr : hi - x ≤ r) : f x = true :=
  allNatRange_spec (hi - r) (hi - (hi - r) + 1) f h x (by omega) (by omega)

private def checkDiagGen (k0 k1 k2 k3 : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let r0 := 4 - ((k0 - 2) + (k1 - 2) + (k2 - 2) + (k3 - 2))
  let h01 := k0 + k1 - 2
  let h02 := k0 + k2 - 2
  let h03 := k0 + k3 - 2
  let h12 := k1 + k2 - 2
  let h13 := k1 + k3 - 2
  let h23 := k2 + k3 - 2
  allNatRange (h01 - r0) (h01 - (h01 - r0) + 1) fun g01 =>
  let r1 := r0 - (h01 - g01)
  allNatRange (h02 - r1) (h02 - (h02 - r1) + 1) fun g02 =>
  let r2 := r1 - (h02 - g02)
  allNatRange (h03 - r2) (h03 - (h03 - r2) + 1) fun g03 =>
  let r3 := r2 - (h03 - g03)
  allNatRange (h12 - r3) (h12 - (h12 - r3) + 1) fun g12 =>
  let r4 := r3 - (h12 - g12)
  allNatRange (h13 - r4) (h13 - (h13 - r4) + 1) fun g13 =>
  let r5 := r4 - (h13 - g13)
  allNatRange (h23 - r5) (h23 - (h23 - r5) + 1) fun g23 =>
    f g01 g02 g03 g12 g13 g23

private def checkDiag (k0 k1 k2 k3 : ℕ) : Bool :=
  checkDiagGen k0 k1 k2 k3 fun g01 g02 g03 g12 g13 g23 =>
    checkMatrix (2 * (k0 : ℤ)) (2 * (k1 : ℤ)) (2 * (k2 : ℤ)) (2 * (k3 : ℤ))
      (g01 : ℤ) (g02 : ℤ) (g03 : ℤ) (g12 : ℤ) (g13 : ℤ) (g23 : ℤ)

private lemma checkDiag_2222 : checkDiag 2 2 2 2 = true := by decide
private lemma checkDiag_2223 : checkDiag 2 2 2 3 = true := by decide
private lemma checkDiag_2225 : checkDiag 2 2 2 5 = true := by decide
private lemma checkDiag_2226 : checkDiag 2 2 2 6 = true := by decide
private lemma checkDiag_2233 : checkDiag 2 2 3 3 = true := by decide
private lemma checkDiag_2235 : checkDiag 2 2 3 5 = true := by decide
private lemma checkDiag_2333 : checkDiag 2 3 3 3 = true := by decide
private lemma checkDiag_3333 : checkDiag 3 3 3 3 = true := by decide

private lemma checkDiagGen_spec {e0 e1 e2 e3 g01 g02 g03 g12 g13 g23 : ℕ}
    {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hdiag : checkDiagGen (2 + e0) (2 + e1) (2 + e2) (2 + e3) f = true)
    (e01 e02 e03 e12 e13 e23 : ℕ)
    (he01 : g01 + e01 = e0 + e1 + 2) (he02 : g02 + e02 = e0 + e2 + 2)
    (he03 : g03 + e03 = e0 + e3 + 2) (he12 : g12 + e12 = e1 + e2 + 2)
    (he13 : g13 + e13 = e1 + e3 + 2) (he23 : g23 + e23 = e2 + e3 + 2)
    (hexc : e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12 + e13 + e23 ≤ 4) :
    f g01 g02 g03 g12 g13 g23 = true := by
  have hs0 : (2 + e0 - 2) + (2 + e1 - 2) + (2 + e2 - 2) + (2 + e3 - 2) = e0 + e1 + e2 + e3 := by
    simp
  have hh01 : 2 + e0 + (2 + e1) - 2 = e0 + e1 + 2 := by clear * -; omega
  have hh02 : 2 + e0 + (2 + e2) - 2 = e0 + e2 + 2 := by clear * -; omega
  have hh03 : 2 + e0 + (2 + e3) - 2 = e0 + e3 + 2 := by clear * -; omega
  have hh12 : 2 + e1 + (2 + e2) - 2 = e1 + e2 + 2 := by clear * -; omega
  have hh13 : 2 + e1 + (2 + e3) - 2 = e1 + e3 + 2 := by clear * -; omega
  have hh23 : 2 + e2 + (2 + e3) - 2 = e2 + e3 + 2 := by clear * -; omega
  have hsub1 : e0 + e1 + 2 - g01 = e01 := Nat.sub_eq_of_eq_add (he01.symm.trans (add_comm g01 e01))
  have hsub2 : e0 + e2 + 2 - g02 = e02 := Nat.sub_eq_of_eq_add (he02.symm.trans (add_comm g02 e02))
  have hsub3 : e0 + e3 + 2 - g03 = e03 := Nat.sub_eq_of_eq_add (he03.symm.trans (add_comm g03 e03))
  have hsub4 : e1 + e2 + 2 - g12 = e12 := Nat.sub_eq_of_eq_add (he12.symm.trans (add_comm g12 e12))
  have hsub5 : e1 + e3 + 2 - g13 = e13 := Nat.sub_eq_of_eq_add (he13.symm.trans (add_comm g13 e13))
  have hsub6 : e2 + e3 + 2 - g23 = e23 := Nat.sub_eq_of_eq_add (he23.symm.trans (add_comm g23 e23))
  unfold checkDiagGen at hdiag
  simp only [hs0, hh01, hh02, hh03, hh12, hh13, hh23] at hdiag
  have h1 := allNatRange_bounds (e0 + e1 + 2) (4 - (e0 + e1 + e2 + e3)) _ hdiag g01
    (Nat.le.intro he01) (hsub1 ▸ Nat.le_sub_of_add_le (by clear * - hexc; omega))
  have hr1 : 4 - (e0 + e1 + e2 + e3) - e01 = 4 - (e0 + e1 + e2 + e3 + e01) := Nat.sub_sub _ _ _
  simp only [hsub1, hr1] at h1
  have h2 := allNatRange_bounds (e0 + e2 + 2) (4 - (e0 + e1 + e2 + e3 + e01)) _ h1 g02
    (Nat.le.intro he02) (hsub2 ▸ Nat.le_sub_of_add_le (by clear * - hexc; omega))
  have hr2 : 4 - (e0 + e1 + e2 + e3 + e01) - e02 = 4 - (e0 + e1 + e2 + e3 + e01 + e02) :=
    Nat.sub_sub _ _ _
  simp only [hsub2, hr2] at h2
  have h3 := allNatRange_bounds (e0 + e3 + 2) (4 - (e0 + e1 + e2 + e3 + e01 + e02)) _ h2 g03
    (Nat.le.intro he03) (hsub3 ▸ Nat.le_sub_of_add_le (by clear * - hexc; omega))
  have hr3 : 4 - (e0 + e1 + e2 + e3 + e01 + e02) - e03 =
      4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03) := Nat.sub_sub _ _ _
  simp only [hsub3, hr3] at h3
  have h4 := allNatRange_bounds (e1 + e2 + 2) (4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03)) _ h3 g12
    (Nat.le.intro he12) (hsub4 ▸ Nat.le_sub_of_add_le (by clear * - hexc; omega))
  have hr4 : 4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03) - e12 =
      4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12) := Nat.sub_sub _ _ _
  simp only [hsub4, hr4] at h4
  have h5 := allNatRange_bounds (e1 + e3 + 2)
      (4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12)) _ h4 g13
    (Nat.le.intro he13) (hsub5 ▸ Nat.le_sub_of_add_le (by clear * - hexc; omega))
  have hr5 : 4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12) - e13 =
      4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12 + e13) := Nat.sub_sub _ _ _
  simp only [hsub5, hr5] at h5
  exact allNatRange_bounds (e2 + e3 + 2)
      (4 - (e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12 + e13)) _ h5 g23
    (Nat.le.intro he23) (hsub6 ▸ Nat.le_sub_of_add_le (by clear * - hexc; omega))

private lemma e4_cases (e0 e1 e2 e3 : ℕ)
    (hsum : e0 + e1 + e2 + e3 ≤ 4)
    (hord : e0 ≤ e1 ∧ e1 ≤ e2 ∧ e2 ≤ e3)
    (hne : e0 ≠ 2 ∧ e1 ≠ 2 ∧ e2 ≠ 2 ∧ e3 ≠ 2) :
    (e0 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 0) ∨
    (e0 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 1) ∨
    (e0 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 3) ∨
    (e0 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 4) ∨
    (e0 = 0 ∧ e1 = 0 ∧ e2 = 1 ∧ e3 = 1) ∨
    (e0 = 0 ∧ e1 = 0 ∧ e2 = 1 ∧ e3 = 3) ∨
    (e0 = 0 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1) ∨
    (e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1) := by
  omega

private lemma valid_gram4_isOneOfSix {d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ}
    (hd0 : 4 ≤ d0 ∧ Even d0 ∧ d0 ≠ 8)
    (hd1 : 4 ≤ d1 ∧ Even d1 ∧ d1 ≠ 8)
    (hd2 : 4 ≤ d2 ∧ Even d2 ∧ d2 ≠ 8)
    (hd3 : 4 ≤ d3 ∧ Even d3 ∧ d3 ≠ 8)
    (hsort : d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3)
    (hg01_lo : 0 ≤ g01) (hg01_hi : 2 * g01 ≤ d0 + d1 - 4)
    (hg02_lo : 0 ≤ g02) (hg02_hi : 2 * g02 ≤ d0 + d2 - 4)
    (hg03_lo : 0 ≤ g03) (hg03_hi : 2 * g03 ≤ d0 + d3 - 4)
    (hg12_lo : 0 ≤ g12) (hg12_hi : 2 * g12 ≤ d1 + d2 - 4)
    (hg13_lo : 0 ≤ g13) (hg13_hi : 2 * g13 ≤ d1 + d3 - 4)
    (hg23_lo : 0 ≤ g23) (hg23_hi : 2 * g23 ≤ d2 + d3 - 4)
    (hexc : (d0 - 4) + (d1 - 4) + (d2 - 4) + (d3 - 4) +
      (d0 + d1 - 2 * g01 - 4) + (d0 + d2 - 2 * g02 - 4) + (d0 + d3 - 2 * g03 - 4) +
      (d1 + d2 - 2 * g12 - 4) + (d1 + d3 - 2 * g13 - 4) + (d2 + d3 - 2 * g23 - 4) ≤ 8)
    (hdet : 0 < det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)
    (hqd : quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 <
      8 * det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)
    (hkill : ∀ p ∈ killerList,
      let nrm := evalQuad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p.1 p.2.1 p.2.2.1 p.2.2.2
      let cd := p.1 * d0 + p.2.1 * d1 + p.2.2.1 * d2 + p.2.2.2 * d3
      4 ≤ nrm ∧ nrm ≠ 8 ∧ cd ≤ nrm) :
    isOneOfSix d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 = true := by
  have hcm : checkMatrix d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 = true := by
    clear hdet hqd hkill
    rcases hd0.2.1 with ⟨k0i, hk0i⟩
    rcases hd1.2.1 with ⟨k1i, hk1i⟩
    rcases hd2.2.1 with ⟨k2i, hk2i⟩
    rcases hd3.2.1 with ⟨k3i, hk3i⟩
    obtain ⟨e0, he0⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k0i - 2)
    obtain ⟨e1, he1⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k1i - 2)
    obtain ⟨e2, he2⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k2i - 2)
    obtain ⟨e3, he3⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k3i - 2)
    obtain ⟨n01, hn01⟩ := Int.eq_ofNat_of_zero_le hg01_lo
    obtain ⟨n02, hn02⟩ := Int.eq_ofNat_of_zero_le hg02_lo
    obtain ⟨n03, hn03⟩ := Int.eq_ofNat_of_zero_le hg03_lo
    obtain ⟨n12, hn12⟩ := Int.eq_ofNat_of_zero_le hg12_lo
    obtain ⟨n13, hn13⟩ := Int.eq_ofNat_of_zero_le hg13_lo
    obtain ⟨n23, hn23⟩ := Int.eq_ofNat_of_zero_le hg23_lo
    obtain ⟨e01, he01i⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k0i + k1i - 2 - g01)
    obtain ⟨e02, he02i⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k0i + k2i - 2 - g02)
    obtain ⟨e03, he03i⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k0i + k3i - 2 - g03)
    obtain ⟨e12, he12i⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k1i + k2i - 2 - g12)
    obtain ⟨e13, he13i⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k1i + k3i - 2 - g13)
    obtain ⟨e23, he23i⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k2i + k3i - 2 - g23)
    have he_sum : e0 + e1 + e2 + e3 + e01 + e02 + e03 + e12 + e13 + e23 ≤ 4 := by omega
    have he_ord : e0 ≤ e1 ∧ e1 ≤ e2 ∧ e2 ≤ e3 := by omega
    have he_ne2 : e0 ≠ 2 ∧ e1 ≠ 2 ∧ e2 ≠ 2 ∧ e3 ≠ 2 := by omega
    have hcd : checkDiag (2 + e0) (2 + e1) (2 + e2) (2 + e3) = true := by
      have hcases := e4_cases e0 e1 e2 e3 (by omega) he_ord he_ne2
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact checkDiag_2222
      · exact checkDiag_2223
      · exact checkDiag_2225
      · exact checkDiag_2226
      · exact checkDiag_2233
      · exact checkDiag_2235
      · exact checkDiag_2333
      · exact checkDiag_3333
    have hcm_nat := checkDiagGen_spec (g01 := n01) (g02 := n02) (g03 := n03)
      (g12 := n12) (g13 := n13) (g23 := n23) hcd e01 e02 e03 e12 e13 e23
      (by clear hcd; omega) (by clear hcd; omega) (by clear hcd; omega)
      (by clear hcd; omega) (by clear hcd; omega) (by clear hcd; omega) he_sum
    have hd0e : d0 = 2 * ((2 + e0 : ℕ) : ℤ) := by clear hcd hcm_nat; omega
    have hd1e : d1 = 2 * ((2 + e1 : ℕ) : ℤ) := by clear hcd hcm_nat; omega
    have hd2e : d2 = 2 * ((2 + e2 : ℕ) : ℤ) := by clear hcd hcm_nat; omega
    have hd3e : d3 = 2 * ((2 + e3 : ℕ) : ℤ) := by clear hcd hcm_nat; omega
    rw [hd0e, hd1e, hd2e, hd3e, hn01, hn02, hn03, hn12, hn13, hn23]
    exact hcm_nat
  have hkb : ∀ p ∈ killerList,
      killerBad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p.1 p.2.1 p.2.2.1 p.2.2.2 = false := by
    intro p hp
    have hk := hkill p hp
    unfold killerBad
    rw [Bool.eq_false_iff]
    intro hbad
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hbad
    rcases hbad with (h1 | h2) | h3
    · exact not_lt.mpr hk.1 h1
    · exact hk.2.1 h2
    · exact not_lt.mpr hk.2.2 h3
  have hk1' := hkb (-1, -1, 1, 0) (by simp [killerList])
  have hk2' := hkb (-1, 0, -1, 1) (by simp [killerList])
  have hk3' := hkb (-1, -1, 0, 1) (by simp [killerList])
  have hk4' := hkb (0, -1, -1, 1) (by simp [killerList])
  have hk5' := hkb (-1, 1, -1, 1) (by simp [killerList])
  have hk6' := hkb (-1, 1, -1, 0) (by simp [killerList])
  unfold checkMatrix at hcm
  have hdet_f : decide (det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ≤ 0) = false :=
    decide_eq_false (not_le.mpr hdet)
  have hqd_f : decide (8 * det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ≤
      quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23) = false :=
    decide_eq_false (not_le.mpr hqd)
  simp only [hk1', hk2', hk3', hk4', hk5', hk6', Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, hdet_f, hqd_f] at hcm
  exact hcm

/-! ### Part 2: Elementary lattice lemmas (integrality, no-norm-8, G_81 deep-hole killer) -/

section Lattice

variable {n : ℕ}

private lemma inner_int_of_even (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    {u v : Euc n} (hu : u ∈ L) (hv : v ∈ L) :
    ∃ m : ℤ, ⟪u, v⟫_ℝ = (m : ℝ) := by
  obtain ⟨ku, hku⟩ := heven u hu
  obtain ⟨kv, hkv⟩ := heven v hv
  obtain ⟨kuv, hkuv⟩ := heven (u + v) (L.add_mem hu hv)
  refine ⟨kuv - ku - kv, ?_⟩
  have hexp : ⟪u + v, u + v⟫_ℝ = ⟪u, u⟫_ℝ + 2 * ⟪u, v⟫_ℝ + ⟪v, v⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm v u]
    ring
  push_cast
  linarith

private lemma norm_sq_ge_four (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    {v : Euc n} (hv : v ∈ L) (hne : v ≠ 0) :
    (4 : ℝ) ≤ ⟪v, v⟫_ℝ := by
  obtain ⟨k, hk⟩ := heven v hv
  have hpos : 0 < ⟪v, v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hkpos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by linarith
    exact Int.cast_pos.mp this
  have hkne1 : k ≠ 1 := by
    intro h1
    apply hroot v hv
    rw [hk, h1]; norm_num
  have hkge2 : (2 : ℤ) ≤ k := by omega
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge2
  linarith

/-- Lemma 1 (3-line No-Norm-8 Lemma): no lattice vector has squared norm 8. -/
private lemma no_norm_eight (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    (hcov : ∀ x : (Euc n), ∃ w ∈ L, ‖x - w‖ ^ 2 < 2)
    {z : Euc n} (hz : z ∈ L) :
    ⟪z, z⟫_ℝ ≠ 8 := by
  intro hz8
  obtain ⟨w, hw, hdist⟩ := hcov ((1 / 2 : ℝ) • z)
  obtain ⟨kw, hkw⟩ := heven w hw
  obtain ⟨m, hm⟩ := inner_int_of_even L heven hz hw
  have hexp : ‖(1 / 2 : ℝ) • z - w‖ ^ 2 = 2 - (m : ℝ) + 2 * (kw : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm z w]
    simp only [conj_trivial]
    rw [hz8, hm, hkw]
    ring
  rw [hexp] at hdist
  have hint : (2 * kw : ℤ) + 1 ≤ m := by
    have hlt : ((2 - m + 2 * kw : ℤ) : ℝ) < (2 : ℤ) := by push_cast; linarith
    have hlt' : (2 - m + 2 * kw : ℤ) < 2 := Int.cast_lt.mp hlt
    omega
  have hw0 : w ≠ 0 := by
    intro h0
    subst h0
    have hkw0 : kw = 0 := by
      have h1 : (2 * (kw : ℝ)) = 0 := by rw [← hkw, inner_zero_left]
      have h2 : (kw : ℝ) = 0 := by linarith
      exact Int.cast_eq_zero.mp h2
    have hm0 : m = 0 := by
      have : (m : ℝ) = 0 := by rw [← hm, inner_zero_right]
      exact Int.cast_eq_zero.mp this
    omega
  have hwz : z - w ≠ 0 := by
    intro h0
    have heq : w = z := (sub_eq_zero.mp h0).symm
    subst heq
    have hkw4 : kw = 4 := by
      have h1 : (2 * (kw : ℝ)) = 8 := by rw [← hkw, hz8]
      have h2 : (kw : ℝ) = ((4 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_inj.mp h2
    have hm8 : m = 8 := by
      have h1 : (m : ℝ) = ((8 : ℤ) : ℝ) := by rw [← hm, hz8]; push_cast; ring
      exact Int.cast_inj.mp h1
    omega
  have hw_ge4 : (4 : ℝ) ≤ ⟪w, w⟫_ℝ := norm_sq_ge_four L heven hroot hw hw0
  have hzw_ge4 : (4 : ℝ) ≤ ⟪z - w, z - w⟫_ℝ :=
    norm_sq_ge_four L heven hroot (L.sub_mem hz hw) hwz
  have hzw_exp : ⟪z - w, z - w⟫_ℝ = 8 - 2 * (m : ℝ) + 2 * (kw : ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm z w, hz8, hm, hkw]
    ring
  have h1 : (2 * (m : ℝ)) ≤ 2 * (kw : ℝ) + 4 := by linarith
  have h2 : (4 : ℝ) ≤ 2 * (kw : ℝ) := by linarith
  have h3 : (m : ℝ) ≤ 2 * (kw : ℝ) := by linarith
  have h4 : (2 * (kw : ℝ)) + 1 ≤ (m : ℝ) := by exact_mod_cast hint
  linarith

private lemma kill_G81_arith (kw p0 p1 p2 p3 : ℤ)
    (hlin : 3 * (2 * kw) < 2 * ((p2 + p3) - 2 * (p0 + p1)))
    (hbessel : (2 * (p0 + p1) - (p2 + p3)) ^ 2 + ((p0 + p1) - 2 * (p2 + p3)) ^ 2 +
      3 * (p0 - p1) ^ 2 + 3 * (p2 - p3) ^ 2 ≤ 18 * (2 * kw))
    (hkw_ge2 : 2 ≤ kw)
    (hp0_c : (2 * kw + 2 * p0 + 4 = 0) ∨ (4 ≤ 2 * kw + 2 * p0 + 4 ∧ 2 * kw + 2 * p0 + 4 ≠ 8))
    (hp1_c : (2 * kw + 2 * p1 + 4 = 0) ∨ (4 ≤ 2 * kw + 2 * p1 + 4 ∧ 2 * kw + 2 * p1 + 4 ≠ 8))
    (hp2_c : (2 * kw + 2 * p2 + 4 = 0) ∨ (4 ≤ 2 * kw + 2 * p2 + 4 ∧ 2 * kw + 2 * p2 + 4 ≠ 8))
    (hp3_c : (2 * kw + 2 * p3 + 4 = 0) ∨ (4 ≤ 2 * kw + 2 * p3 + 4 ∧ 2 * kw + 2 * p3 + 4 ≠ 8))
    (hw_ne_neg_u0 : 2 * kw + 2 * p0 + 4 ≠ 0)
    (hw_ne_neg_u1 : 2 * kw + 2 * p1 + 4 ≠ 0) : False := by
  set s : ℤ := p0 + p1
  set t : ℤ := p2 + p3
  set d1 : ℤ := p0 - p1
  set d2 : ℤ := p2 - p3
  have hkw_lt4 : kw < 4 := by
    have h1 : 3 * kw + 1 ≤ t - 2 * s := by omega
    have hsq : (3 * kw + 1) ^ 2 ≤ (2 * s - t) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (s - 2 * t), sq_nonneg d1, sq_nonneg d2]
  have hkw23 : kw = 2 ∨ kw = 3 := by omega
  rcases hkw23 with rfl | rfl
  · have hp0_ge : -2 ≤ p0 := by omega
    have hp1_ge : -2 ≤ p1 := by omega
    have hts : 7 ≤ t - 2 * s := by omega
    have hsq1 : 49 ≤ (2 * s - t) ^ 2 := by nlinarith
    have hsq2 : (s - 2 * t) ^ 2 ≤ 23 := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    have hs2t : -4 ≤ s - 2 * t ∧ s - 2 * t ≤ 4 := by constructor <;> nlinarith
    have hs_eq : s = -4 := by omega
    have ht_lo : -1 ≤ t := by omega
    have ht_hi : t ≤ 0 := by omega
    have ht_eq : t = -1 := by
      by_contra hne
      have ht0 : t = 0 := by omega
      nlinarith [sq_nonneg d1, sq_nonneg d2]
    have hd2_sq : 3 * d2 ^ 2 ≤ 19 := by nlinarith [sq_nonneg d1]
    have hd2_bd : -2 ≤ d2 ∧ d2 ≤ 2 := by constructor <;> nlinarith
    omega
  · have hp0_ge : -3 ≤ p0 := by omega
    have hp1_ge : -3 ≤ p1 := by omega
    have hts : 10 ≤ t - 2 * s := by omega
    have hsq1 : 100 ≤ (2 * s - t) ^ 2 := by nlinarith
    have hsq2 : (s - 2 * t) ^ 2 ≤ 8 := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    have hs2t : -2 ≤ s - 2 * t ∧ s - 2 * t ≤ 2 := by constructor <;> nlinarith
    have hs_eq : s = -6 := by omega
    have ht_eq : t = -2 := by omega
    have hd2_sq : 3 * d2 ^ 2 ≤ 4 := by nlinarith [sq_nonneg d1]
    have hd2_bd : -1 ≤ d2 ∧ d2 ≤ 1 := by constructor <;> nlinarith
    omega

/-- Lemma 2 (10-line Kill Shot on G_81 = A_2 ⊗ A_2 inside arbitrary R^n). -/
private lemma kill_G81 (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    (hcov : ∀ x : (Euc n), ∃ w ∈ L, ‖x - w‖ ^ 2 < 2)
    (u0 u1 u2 u3 : (Euc n)) (hu0 : u0 ∈ L) (hu1 : u1 ∈ L) (hu2 : u2 ∈ L) (hu3 : u3 ∈ L)
    (h00 : ⟪u0, u0⟫_ℝ = 4) (h11 : ⟪u1, u1⟫_ℝ = 4) (h22 : ⟪u2, u2⟫_ℝ = 4) (h33 : ⟪u3, u3⟫_ℝ = 4)
    (h01 : ⟪u0, u1⟫_ℝ = 1) (h02 : ⟪u0, u2⟫_ℝ = 2) (h03 : ⟪u0, u3⟫_ℝ = 2)
    (h12 : ⟪u1, u2⟫_ℝ = 2) (h13 : ⟪u1, u3⟫_ℝ = 2) (h23 : ⟪u2, u3⟫_ℝ = 1) :
    False := by
  have h10 : ⟪u1, u0⟫_ℝ = 1 := by rw [real_inner_comm, h01]
  have h20 : ⟪u2, u0⟫_ℝ = 2 := by rw [real_inner_comm, h02]
  have h30 : ⟪u3, u0⟫_ℝ = 2 := by rw [real_inner_comm, h03]
  have h21 : ⟪u2, u1⟫_ℝ = 2 := by rw [real_inner_comm, h12]
  have h31 : ⟪u3, u1⟫_ℝ = 2 := by rw [real_inner_comm, h13]
  have h32 : ⟪u3, u2⟫_ℝ = 1 := by rw [real_inner_comm, h23]
  let a1 : (Euc n) := (2 : ℝ) • u0 + (2 : ℝ) • u1 - u2 - u3
  let a2 : (Euc n) := u0 + u1 - (2 : ℝ) • u2 - (2 : ℝ) • u3
  let a3 : (Euc n) := u0 - u1
  let a4 : (Euc n) := u2 - u3
  have ha11 : ⟪a1, a1⟫_ℝ = 18 := by
    simp only [a1, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial,
      h00, h11, h22, h33, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32]
    ring
  have ha22 : ⟪a2, a2⟫_ℝ = 18 := by
    simp only [a2, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial,
      h00, h11, h22, h33, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32]
    ring
  have ha33 : ⟪a3, a3⟫_ℝ = 6 := by
    simp only [a3, inner_sub_left, inner_sub_right, h00, h11, h01, h10]; ring
  have ha44 : ⟪a4, a4⟫_ℝ = 6 := by
    simp only [a4, inner_sub_left, inner_sub_right, h22, h33, h23, h32]; ring
  have ha12 : ⟪a1, a2⟫_ℝ = 0 := by
    simp only [a1, a2, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial,
      h00, h11, h22, h33, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32]
    ring
  have ha13 : ⟪a1, a3⟫_ℝ = 0 := by
    simp only [a1, a3, inner_add_left, inner_sub_left, inner_sub_right,
      inner_smul_left, conj_trivial, h00, h11, h01, h10, h20, h30, h21, h31]
    ring
  have ha14 : ⟪a1, a4⟫_ℝ = 0 := by
    simp only [a1, a4, inner_add_left, inner_sub_left, inner_sub_right,
      inner_smul_left, conj_trivial, h22, h33, h02, h03, h12, h13, h23, h32]
    ring
  have ha23 : ⟪a2, a3⟫_ℝ = 0 := by
    simp only [a2, a3, inner_add_left, inner_sub_left, inner_sub_right,
      inner_smul_left, conj_trivial, h00, h11, h01, h10, h20, h30, h21, h31]
    ring
  have ha24 : ⟪a2, a4⟫_ℝ = 0 := by
    simp only [a2, a4, inner_add_left, inner_sub_left, inner_sub_right,
      inner_smul_left, conj_trivial, h22, h33, h02, h03, h12, h13, h23, h32]
    ring
  have ha34 : ⟪a3, a4⟫_ℝ = 0 := by
    simp only [a3, a4, inner_sub_left, inner_sub_right, h02, h03, h12, h13]
    ring
  -- Deep hole x = -(1/3) • a1 has ||x||^2 = 2
  let x : (Euc n) := (-(1 / 3 : ℝ)) • a1
  have hxx : ⟪x, x⟫_ℝ = 2 := by
    simp only [x, inner_smul_left, inner_smul_right, conj_trivial, ha11]; ring
  obtain ⟨w, hw, hdist⟩ := hcov x
  obtain ⟨kw, hkw⟩ := heven w hw
  obtain ⟨p0, hp0⟩ := inner_int_of_even L heven hu0 hw
  obtain ⟨p1, hp1⟩ := inner_int_of_even L heven hu1 hw
  obtain ⟨p2, hp2⟩ := inner_int_of_even L heven hu2 hw
  obtain ⟨p3, hp3⟩ := inner_int_of_even L heven hu3 hw
  -- Set s = p0 + p1, t = p2 + p3, d1 = p0 - p1, d2 = p2 - p3
  let s : ℤ := p0 + p1
  let t : ℤ := p2 + p3
  let d1 : ℤ := p0 - p1
  let d2 : ℤ := p2 - p3
  have hwa1 : ⟪a1, w⟫_ℝ = ((2 * s - t : ℤ) : ℝ) := by
    simp only [a1, s, t, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial,
      hp0, hp1, hp2, hp3]
    push_cast; ring
  have hwa2 : ⟪a2, w⟫_ℝ = ((s - 2 * t : ℤ) : ℝ) := by
    simp only [a2, s, t, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial,
      hp0, hp1, hp2, hp3]
    push_cast; ring
  have hwa3 : ⟪a3, w⟫_ℝ = (d1 : ℝ) := by
    simp only [a3, d1, inner_sub_left, hp0, hp1]; push_cast; ring
  have hwa4 : ⟪a4, w⟫_ℝ = (d2 : ℝ) := by
    simp only [a4, d2, inner_sub_left, hp2, hp3]; push_cast; ring
  -- Covering inequality: ||x - w||^2 < 2 => ||w||^2 < 2 <x, w>
  have hxw : ⟪x, w⟫_ℝ = (-(1 / 3 : ℝ)) * ((2 * s - t : ℤ) : ℝ) := by
    simp only [x, inner_smul_left, conj_trivial, hwa1]
  have hcov_ineq : 2 * (kw : ℝ) < 2 * ⟪x, w⟫_ℝ := by
    have hexp : ‖x - w‖ ^ 2 = ⟪x, x⟫_ℝ - 2 * ⟪x, w⟫_ℝ + ⟪w, w⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm w x]
      ring
    rw [hexp, hxx, hkw] at hdist
    linarith
  have hlin : 3 * (2 * kw) < 2 * (t - 2 * s) := by
    have hR : ((3 * (2 * kw) : ℤ) : ℝ) < ((2 * (t - 2 * s) : ℤ) : ℝ) := by
      push_cast; rw [hxw] at hcov_ineq; push_cast at hcov_ineq; linarith
    exact Int.cast_lt.mp hR
  -- Bessel inequality via 0 <= ||18•w - (2s-t)•a1 - (s-2t)•a2 - 3*d1•a3 - 3*d2•a4||^2
  have hbessel : (2 * s - t) ^ 2 + (s - 2 * t) ^ 2 + 3 * d1 ^ 2 + 3 * d2 ^ 2 ≤ 18 * (2 * kw) := by
    let r : (Euc n) := (18 : ℝ) • w - ((2 * s - t : ℤ) : ℝ) • a1 - ((s - 2 * t : ℤ) : ℝ) • a2 -
      ((3 * d1 : ℤ) : ℝ) • a3 - ((3 * d2 : ℤ) : ℝ) • a4
    have hr0 : 0 ≤ ⟪r, r⟫_ℝ := real_inner_self_nonneg
    have hrexp : ⟪r, r⟫_ℝ =
        18 * (18 * (2 * (kw : ℝ)) -
          (((2 * s - t : ℤ) : ℝ) ^ 2 + ((s - 2 * t : ℤ) : ℝ) ^ 2 +
            3 * (d1 : ℝ) ^ 2 + 3 * (d2 : ℝ) ^ 2)) := by
      have ha21 : ⟪a2, a1⟫_ℝ = 0 := by rw [real_inner_comm, ha12]
      have ha31 : ⟪a3, a1⟫_ℝ = 0 := by rw [real_inner_comm, ha13]
      have ha41 : ⟪a4, a1⟫_ℝ = 0 := by rw [real_inner_comm, ha14]
      have ha32 : ⟪a3, a2⟫_ℝ = 0 := by rw [real_inner_comm, ha23]
      have ha42 : ⟪a4, a2⟫_ℝ = 0 := by rw [real_inner_comm, ha24]
      have ha43 : ⟪a4, a3⟫_ℝ = 0 := by rw [real_inner_comm, ha34]
      have hw1' : ⟪w, a1⟫_ℝ = ((2 * s - t : ℤ) : ℝ) := by rw [real_inner_comm, hwa1]
      have hw2' : ⟪w, a2⟫_ℝ = ((s - 2 * t : ℤ) : ℝ) := by rw [real_inner_comm, hwa2]
      have hw3' : ⟪w, a3⟫_ℝ = (d1 : ℝ) := by rw [real_inner_comm, hwa3]
      have hw4' : ⟪w, a4⟫_ℝ = (d2 : ℝ) := by rw [real_inner_comm, hwa4]
      simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hkw, ha11, ha22, ha33, ha44,
        ha12, ha13, ha14, ha23, ha24, ha34, ha21, ha31, ha41, ha32, ha42, ha43,
        hwa1, hwa2, hwa3, hwa4, hw1', hw2', hw3', hw4']
      push_cast; ring
    have hR : (((2 * s - t) ^ 2 + (s - 2 * t) ^ 2 + 3 * d1 ^ 2 + 3 * d2 ^ 2 : ℤ) : ℝ) ≤
        ((18 * (2 * kw) : ℤ) : ℝ) := by
      rw [hrexp] at hr0
      push_cast at hr0 ⊢
      linarith
    exact Int.cast_le.mp hR
  -- Deduce kw >= 2
  have hkw_pos : 0 < kw := by
    have hnn : (0 : ℝ) ≤ ⟪w, w⟫_ℝ := real_inner_self_nonneg
    have hkw0 : 0 ≤ kw := by
      have h0 : ((0 : ℤ) : ℝ) ≤ (kw : ℝ) := by push_cast; linarith
      exact Int.cast_le.mp h0
    by_contra hle
    have hkwz : kw = 0 := by omega
    have hw0 : w = 0 := by
      rw [hkwz] at hkw
      have : ‖w‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq, hkw]; norm_num
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    subst hw0
    rw [inner_zero_right] at hcov_ineq
    rw [hkwz] at hcov_ineq; norm_num at hcov_ineq
  have hkw_ge2 : 2 ≤ kw := by
    by_contra hlt
    have h1 : kw = 1 := by omega
    apply hroot w hw
    rw [hkw, h1]; norm_num
  -- Bounds on p0, p1, p2, p3 from w + u_i not being a root and not having norm 8!
  have hpi : ∀ (u : (Euc n)) (hu : u ∈ L) (hu4 : ⟪u, u⟫_ℝ = 4) (p : ℤ) (hp : ⟪u, w⟫_ℝ = (p : ℝ)),
      (2 * kw + 2 * p + 4 = 0) ∨ (4 ≤ 2 * kw + 2 * p + 4 ∧ 2 * kw + 2 * p + 4 ≠ 8) := by
    intro u hu hu4 p hp
    have hwu : ⟪w + u, w + u⟫_ℝ = ((2 * kw + 2 * p + 4 : ℤ) : ℝ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm u w, hkw, hu4, hp]
      push_cast; ring
    by_cases h0 : w + u = 0
    · left
      rw [h0, inner_zero_left] at hwu
      exact Int.cast_eq_zero.mp hwu.symm
    · right
      have hge := norm_sq_ge_four L heven hroot (L.add_mem hw hu) h0
      have hne8 := no_norm_eight L heven hroot hcov (L.add_mem hw hu)
      rw [hwu] at hge hne8
      refine ⟨by exact_mod_cast hge, ?_⟩
      intro heq
      apply hne8
      rw [heq]; norm_num
  have hp0_c := hpi u0 hu0 h00 p0 hp0
  have hp1_c := hpi u1 hu1 h11 p1 hp1
  have hp2_c := hpi u2 hu2 h22 p2 hp2
  have hp3_c := hpi u3 hu3 h33 p3 hp3
  -- Also note w ≠ -u0 and w ≠ -u1 (if w = -u0 then ‖x - w‖^2 = 2, contradicting hdist < 2!)
  have hw_ne_neg_u0 : 2 * kw + 2 * p0 + 4 ≠ 0 := by
    intro h0
    have heq : w + u0 = 0 := by
      have hwu : ‖w + u0‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm u0 w, hkw, h00, hp0]
        have : ((2 * kw + 2 * p0 + 4 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwu)
    have hwu0 : w = -u0 := eq_neg_of_add_eq_zero_left heq
    subst hwu0
    have : ‖x - -u0‖ ^ 2 = 2 := by
      rw [sub_neg_eq_add, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_comm x u0, hxx, h00]
      have hx0 : ⟪x, u0⟫_ℝ = -2 := by
        simp only [x, a1, inner_smul_left, inner_add_left, inner_sub_left, conj_trivial,
          h00, h10, h20, h30]; ring
      linarith
    linarith
  have hw_ne_neg_u1 : 2 * kw + 2 * p1 + 4 ≠ 0 := by
    intro h0
    have heq : w + u1 = 0 := by
      have hwu : ‖w + u1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm u1 w, hkw, h11, hp1]
        have : ((2 * kw + 2 * p1 + 4 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwu)
    have hwu1 : w = -u1 := eq_neg_of_add_eq_zero_left heq
    subst hwu1
    have : ‖x - -u1‖ ^ 2 = 2 := by
      rw [sub_neg_eq_add, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_comm x u1, hxx, h11]
      have hx1 : ⟪x, u1⟫_ℝ = -2 := by
        simp only [x, a1, inner_smul_left, inner_add_left, inner_sub_left, conj_trivial,
          h01, h11, h21, h31]; ring
      linarith
    linarith
  exact kill_G81_arith kw p0 p1 p2 p3 hlin hbessel hkw_ge2 hp0_c hp1_c hp2_c hp3_c
    hw_ne_neg_u0 hw_ne_neg_u1

/-! ### Part 3: Finiteness of lattice balls and 4-step empty-sphere inflation -/

private lemma finite_lattice_closedBall (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    (x : (Euc n)) (R : ℝ) :
    {w : (Euc n) | w ∈ L ∧ ‖w - x‖ ≤ R}.Finite := by
  have hsep : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → (2 : ℝ) ≤ dist u v := by
    intro u hu v hv huv
    have hge := norm_sq_ge_four L heven hroot (L.sub_mem hu hv) (sub_ne_zero.mpr huv)
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm] at hge
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hcomp : IsCompact (Metric.closedBall x R) := isCompact_closedBall x R
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun y : (Euc n) => Metric.ball y 1)
    (fun _ => Metric.isOpen_ball) (fun y _ => Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self zero_lt_one⟩)
  have hsub : {w : (Euc n) | w ∈ L ∧ ‖w - x‖ ≤ R} ⊆ ⋃ y ∈ t, ({w : (Euc n) | w ∈ L} ∩ Metric.ball y 1) := by
    intro w ⟨hwL, hwR⟩
    have hmem : w ∈ Metric.closedBall x R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hwR
    have hmem' := ht hmem
    simp only [Set.mem_iUnion] at hmem' ⊢
    obtain ⟨y, hy, hwy⟩ := hmem'
    exact ⟨y, hy, hwL, hwy⟩
  refine ((t.finite_toSet.biUnion fun y _ => ?_)).subset hsub
  refine Set.Subsingleton.finite ?_
  intro u ⟨huL, huy⟩ v ⟨hvL, hvy⟩
  by_contra huv
  have h1 : (2 : ℝ) ≤ dist u v := hsep u huL v hvL huv
  have h2 : dist u v ≤ dist u y + dist y v := dist_triangle u y v
  rw [Metric.mem_ball] at huy hvy
  rw [dist_comm y v] at h2
  linarith

/-- Inductive empty-sphere inflation step: k < n => increase contact dimension from k to k + 1. -/
private lemma empty_sphere_step (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    (hcov : ∀ x : (Euc n), ∃ w ∈ L, ‖x - w‖ ^ 2 < 2)
    {k : ℕ} (hk : k < n)
    (c : (Euc n)) (v : Fin k → (Euc n))
    (hvL : ∀ i, v i ∈ L)
    (hv_ind : LinearIndependent ℝ v)
    (hc2 : ‖c‖ ^ 2 < 2)
    (hempty : ∀ w ∈ L, ‖c‖ ^ 2 ≤ ‖w - c‖ ^ 2)
    (hcontact : ∀ i, ‖v i - c‖ ^ 2 = ‖c‖ ^ 2) :
    ∃ (c' : (Euc n)) (v' : Fin (k + 1) → (Euc n)),
      (∀ i, v' i ∈ L) ∧
      LinearIndependent ℝ v' ∧
      ‖c'‖ ^ 2 < 2 ∧
      (∀ w ∈ L, ‖c'‖ ^ 2 ≤ ‖w - c'‖ ^ 2) ∧
      (∀ i, ‖v' i - c'‖ ^ 2 = ‖c'‖ ^ 2) := by
  let S : Submodule ℝ (Euc n) := Submodule.span ℝ (Set.range v)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ S = k := by
      rw [finrank_span_eq_card hv_ind, Fintype.card_fin]
    have h2 : Module.finrank ℝ S = n := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have horth_ne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    exact hS_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  let u₁ : (Euc n) := (‖u₀‖⁻¹) • u₀
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hu₁_orth : ∀ z ∈ S, ⟪z, u₁⟫_ℝ = 0 := by
    intro z hz
    rw [inner_smul_right, (Submodule.mem_orthogonal S u₀).mp hu₀_mem z hz, mul_zero]
  let u : (Euc n) := if 0 ≤ ⟪c, u₁⟫_ℝ then u₁ else -u₁
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; split_ifs
    · exact hu₁_norm
    · rw [norm_neg]; exact hu₁_norm
  have hu_uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
  have hu_orth : ∀ z ∈ S, ⟪z, u⟫_ℝ = 0 := by
    intro z hz
    dsimp only [u]; split_ifs
    · exact hu₁_orth z hz
    · rw [inner_neg_right, hu₁_orth z hz, neg_zero]
  have hcu : 0 ≤ ⟪c, u⟫_ℝ := by
    dsimp only [u]; split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  -- Key expansion for c(t) = c + t • u:
  have hshift_norm : ∀ t : ℝ, ‖c + t • u‖ ^ 2 = ‖c‖ ^ 2 + 2 * t * ⟪c, u⟫_ℝ + t ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm u c, real_inner_self_eq_norm_sq, hu_uu]
    simp only [conj_trivial]; ring
  have hdiff_exp : ∀ (w : (Euc n)) (t : ℝ),
      ‖w - (c + t • u)‖ ^ 2 - ‖c + t • u‖ ^ 2 = (‖w - c‖ ^ 2 - ‖c‖ ^ 2) - 2 * t * ⟪w, u⟫_ℝ := by
    intro w t
    have h1 : ‖w - (c + t • u)‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, c + t • u⟫_ℝ + ‖c + t • u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (c + t • u) w, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have h2 : ‖w - c‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, c⟫_ℝ + ‖c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm c w, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [h1, h2, inner_add_right, inner_smul_right]
    ring
  -- At t = 2, ||c + 2•u||^2 >= 4 > 2, so some w0 in L satisfies ||w0 - (c+2u)||^2 < 2 < ||c+2u||^2
  obtain ⟨w₀, hw₀L, hw₀_lt⟩ := hcov (c + (2 : ℝ) • u)
  have hc2_ge4 : (4 : ℝ) ≤ ‖c + (2 : ℝ) • u‖ ^ 2 := by
    rw [hshift_norm 2]; nlinarith [sq_nonneg ‖c‖]
  have hw₀_pos_u : 0 < ⟪w₀, u⟫_ℝ := by
    have h1 := hdiff_exp w₀ 2
    have h2 := hempty w₀ hw₀L
    rw [norm_sub_rev] at hw₀_lt
    nlinarith
  have hw₀_ball : ‖w₀ - c‖ ≤ 6 := by
    have htri : ‖w₀ - c‖ ≤ ‖w₀ - (c + (2 : ℝ) • u)‖ + ‖(2 : ℝ) • u‖ := by
      have : w₀ - c = (w₀ - (c + (2 : ℝ) • u)) + (2 : ℝ) • u := by abel
      rw [this]; exact norm_add_le _ _
    have h2u : ‖(2 : ℝ) • u‖ = 2 := by rw [norm_smul, hu_norm]; norm_num
    have hlt2 : ‖w₀ - (c + (2 : ℝ) • u)‖ ≤ 2 := by
      have : ‖(c + (2 : ℝ) • u) - w₀‖ ^ 2 < 2 := hw₀_lt
      rw [norm_sub_rev] at this
      nlinarith [norm_nonneg (w₀ - (c + (2 : ℝ) • u))]
    linarith
  -- Finite nonempty candidate set W = {w ∈ L | ‖w - c‖ ≤ 6 ∧ 0 < ⟪w, u⟫_ℝ}
  have hW_fin : {w : (Euc n) | w ∈ L ∧ ‖w - c‖ ≤ 6 ∧ 0 < ⟪w, u⟫_ℝ}.Finite :=
    (finite_lattice_closedBall L heven hroot c 6).subset fun w ⟨h1, h2, _⟩ => ⟨h1, h2⟩
  let W : Finset (Euc n) := hW_fin.toFinset
  have hW_nonempty : W.Nonempty := ⟨w₀, hW_fin.mem_toFinset.mpr ⟨hw₀L, hw₀_ball, hw₀_pos_u⟩⟩
  let tfun : (Euc n) → ℝ := fun w => (‖w - c‖ ^ 2 - ‖c‖ ^ 2) / (2 * ⟪w, u⟫_ℝ)
  obtain ⟨w_star, hw_star_W, hw_star_min⟩ := W.exists_min_image tfun hW_nonempty
  obtain ⟨hw_star_L, _, hw_star_u⟩ := hW_fin.mem_toFinset.mp hw_star_W
  let t_star : ℝ := tfun w_star
  have ht_nonneg : 0 ≤ t_star :=
    div_nonneg (sub_nonneg.mpr (hempty w_star hw_star_L)) (by linarith)
  have ht_lt2 : t_star < 2 := by
    have hle : t_star ≤ tfun w₀ := hw_star_min w₀ (hW_fin.mem_toFinset.mpr ⟨hw₀L, hw₀_ball, hw₀_pos_u⟩)
    have hlt : tfun w₀ < 2 := by
      dsimp only [tfun]
      rw [div_lt_iff₀ (by linarith : 0 < 2 * ⟪w₀, u⟫_ℝ)]
      have h1 := hdiff_exp w₀ 2
      have hsub : ‖w₀ - (c + (2 : ℝ) • u)‖ ^ 2 = ‖(c + (2 : ℝ) • u) - w₀‖ ^ 2 := by
        rw [norm_sub_rev]
      linarith
    linarith
  let c' : (Euc n) := c + t_star • u
  let v' : Fin (k + 1) → (Euc n) := Fin.snoc v w_star
  -- Prove empty sphere at c'
  have hempty' : ∀ w ∈ L, ‖c'‖ ^ 2 ≤ ‖w - c'‖ ^ 2 := by
    intro w hwL
    have hde := hdiff_exp w t_star
    by_cases hwu : 0 < ⟪w, u⟫_ℝ
    · by_cases hball : ‖w - c‖ ≤ 6
      · have hwW : w ∈ W := hW_fin.mem_toFinset.mpr ⟨hwL, hball, hwu⟩
        have hle : t_star ≤ tfun w := hw_star_min w hwW
        have hmul : t_star * (2 * ⟪w, u⟫_ℝ) ≤ ‖w - c‖ ^ 2 - ‖c‖ ^ 2 :=
          (le_div_iff₀ (by linarith : 0 < 2 * ⟪w, u⟫_ℝ)).mp hle
        linarith
      · -- ‖w - c‖ > 6 => ‖w - c‖^2 - ‖c‖^2 > 4 * ⟪w, u⟫_ℝ > 2 * t_star * ⟪w, u⟫_ℝ
        push Not at hball
        have hcs1 : ⟪w - c, u⟫_ℝ ≤ ‖w - c‖ := by
          have := real_inner_le_norm (w - c) u
          rw [hu_norm, mul_one] at this; exact this
        have hcs2 : ⟪c, u⟫_ℝ ≤ ‖c‖ := by
          have := real_inner_le_norm c u
          rw [hu_norm, mul_one] at this; exact this
        have hwu_le : ⟪w, u⟫_ℝ ≤ ‖w - c‖ + ‖c‖ := by
          have : ⟪w, u⟫_ℝ = ⟪w - c, u⟫_ℝ + ⟪c, u⟫_ℝ := by rw [inner_sub_left]; ring
          linarith
        have hc_lt2 : ‖c‖ < 2 := by nlinarith [norm_nonneg c]
        have hbig : 4 * ⟪w, u⟫_ℝ < ‖w - c‖ ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
        nlinarith
    · have h1 := hempty w hwL
      nlinarith
  -- Prove ‖c'‖^2 < 2
  have hc'2 : ‖c'‖ ^ 2 < 2 := by
    obtain ⟨w, hwL, hlt⟩ := hcov c'
    have h1 := hempty' w hwL
    rw [norm_sub_rev] at hlt
    linarith
  -- Prove LinearIndependent ℝ v'
  have hv'_ind : LinearIndependent ℝ v' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_split : ∑ i : Fin k, g i.castSucc • v i + g (Fin.last k) • w_star = 0 := by
      rw [Fin.sum_univ_castSucc] at hg
      simpa only [v', Fin.snoc_castSucc, Fin.snoc_last] using hg
    have hglast : g (Fin.last k) = 0 := by
      have hinner : ⟪∑ i : Fin k, g i.castSucc • v i + g (Fin.last k) • w_star, u⟫_ℝ = 0 := by
        rw [hg_split, inner_zero_left]
      rw [inner_add_left, inner_smul_left, conj_trivial] at hinner
      have hsum_mem : ∑ i : Fin k, g i.castSucc • v i ∈ S :=
        Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hu_orth _ hsum_mem, zero_add] at hinner
      rcases mul_eq_zero.mp hinner with h0 | h0
      · exact h0
      · linarith
    have hsum0 : ∑ i : Fin k, g i.castSucc • v i = 0 := by
      rw [hglast, zero_smul, add_zero] at hg_split
      exact hg_split
    have hrest := (Fintype.linearIndependent_iff.mp hv_ind) (fun i => g i.castSucc) hsum0
    intro j
    refine Fin.lastCases hglast (fun i => hrest i) j
  refine ⟨c', v', ?_, hv'_ind, hc'2, hempty', ?_⟩
  · intro j
    refine Fin.lastCases (by simp [v', hw_star_L]) (fun i => by simp [v', hvL i]) j
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [v', Fin.snoc_last]
      have hde := hdiff_exp w_star t_star
      have hmul : 2 * t_star * ⟪w_star, u⟫_ℝ = ‖w_star - c‖ ^ 2 - ‖c‖ ^ 2 := by
        dsimp only [t_star, tfun]
        field_simp [hw_star_u.ne']
      dsimp only [c']
      linarith
    · intro i
      simp only [v', Fin.snoc_castSucc]
      have hde := hdiff_exp (v i) t_star
      have hvi_orth : ⟪v i, u⟫_ℝ = 0 := hu_orth (v i) (Submodule.subset_span ⟨i, rfl⟩)
      have hcon := hcontact i
      rw [hvi_orth, hcon] at hde
      dsimp only [c']
      linarith

private lemma exists_empty_sphere_4simplex (hn : 4 ≤ n) (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    (hcov : ∀ x : (Euc n), ∃ w ∈ L, ‖x - w‖ ^ 2 < 2) :
    ∃ (c : (Euc n)) (v : Fin 4 → (Euc n)),
      (∀ i, v i ∈ L) ∧
      LinearIndependent ℝ v ∧
      ‖c‖ ^ 2 < 2 ∧
      (∀ w ∈ L, ‖c‖ ^ 2 ≤ ‖w - c‖ ^ 2) ∧
      (∀ i, ‖v i - c‖ ^ 2 = ‖c‖ ^ 2) := by
  have h0 : ∃ (c : (Euc n)) (v : Fin 0 → (Euc n)),
      (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧ ‖c‖ ^ 2 < 2 ∧
      (∀ w ∈ L, ‖c‖ ^ 2 ≤ ‖w - c‖ ^ 2) ∧ (∀ i, ‖v i - c‖ ^ 2 = ‖c‖ ^ 2) :=
    ⟨0, Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type, by norm_num,
      fun w _ => by simp, fun i => Fin.elim0 i⟩
  obtain ⟨c0, v0, h0L, h0I, h0c, h0e, h0k⟩ := h0
  obtain ⟨c1, v1, h1L, h1I, h1c, h1e, h1k⟩ :=
    empty_sphere_step L heven hroot hcov (by omega) c0 v0 h0L h0I h0c h0e h0k
  obtain ⟨c2, v2, h2L, h2I, h2c, h2e, h2k⟩ :=
    empty_sphere_step L heven hroot hcov (by omega) c1 v1 h1L h1I h1c h1e h1k
  obtain ⟨c3, v3, h3L, h3I, h3c, h3e, h3k⟩ :=
    empty_sphere_step L heven hroot hcov (by omega) c2 v2 h2L h2I h2c h2e h2k
  exact empty_sphere_step L heven hroot hcov (by omega) c3 v3 h3L h3I h3c h3e h3k

/-! ### Part 4: Bridge from 4-simplex to the exact 4x4 Gram matrix and contradiction -/

private lemma det4_eq_matrix_det (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) :
    (Matrix.of (fun i j : Fin 4 => (gram4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i j : ℝ))).det =
      (det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, gram4, det4,
    a00, a01, a02, a03, det3]
  ring

private lemma pos_det4_of_linIndep (v : Fin 4 → (Euc n)) (hv : LinearIndependent ℝ v)
    (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ)
    (hG : ∀ i j : Fin 4, ⟪v i, v j⟫_ℝ = (gram4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i j : ℝ)) :
    0 < det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i j => (gram4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i j : ℝ))
  have hposdef : A.PosDef := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply, ← hG,
        real_inner_comm]
    · intro x hx
      have hquad : (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) =
          ‖∑ i : Fin 4, x i • v i‖ ^ 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
        conv_lhs =>
          arg 2
          ext i
          rw [Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [star_trivial, A, Matrix.of_apply, ← hG, inner_sum,
          inner_smul_left, inner_smul_right, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      have hne : ∑ i : Fin 4, x i • v i ≠ 0 := by
        intro h0
        exact hx (Finsupp.ext fun i => (Fintype.linearIndependent_iff.mp hv) x h0 i)
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hdet_pos : 0 < A.det := hposdef.det_pos
  rw [det4_eq_matrix_det] at hdet_pos
  exact Int.cast_pos.mp hdet_pos

private lemma main_contradiction (hn : 4 ≤ n) (L : Submodule ℤ (Euc n))
    (heven : ∀ v ∈ L, ∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * (k : ℝ))
    (hroot : ∀ v ∈ L, ⟪v, v⟫_ℝ ≠ 2)
    (hcov : ∀ x : (Euc n), ∃ w ∈ L, ‖x - w‖ ^ 2 < 2) :
    False := by
  obtain ⟨c, v₀, hv₀L, hv₀I, hc2, hempty, hcontact₀⟩ :=
    exists_empty_sphere_4simplex hn L heven hroot hcov
  -- Extract integer norms of v₀ and sort v₀ by ascending squared norm!
  choose k₀ hk₀ using fun i => heven (v₀ i) (hv₀L i)
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => k₀ i)
  let v : Fin 4 → (Euc n) := v₀ ∘ σ
  have hvL : ∀ i, v i ∈ L := fun i => hv₀L (σ i)
  have hvI : LinearIndependent ℝ v := hv₀I.comp σ σ.injective
  have hcontact : ∀ i, ‖v i - c‖ ^ 2 = ‖c‖ ^ 2 := fun i => hcontact₀ (σ i)
  have h2vc : ∀ i, 2 * ⟪v i, c⟫_ℝ = ⟪v i, v i⟫_ℝ := by
    intro i
    have hc := hcontact i
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (v i) c] at hc
    linarith
  have hempty_lin : ∀ w ∈ L, 2 * ⟪w, c⟫_ℝ ≤ ⟪w, w⟫_ℝ := by
    intro w hwL
    have he := hempty w hwL
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm w c] at he
    linarith
  -- Extract exact integer Gram matrix entries
  let d : Fin 4 → ℤ := fun i => 2 * k₀ (σ i)
  have hd_eq : ∀ i, ⟪v i, v i⟫_ℝ = (d i : ℝ) := fun i => by
    simp only [v, Function.comp_apply, d, Int.cast_mul, Int.cast_ofNat]
    exact hk₀ (σ i)
  choose G_int hG_int using fun i j => inner_int_of_even L heven (hvL i) (hvL j)
  let d0 := d 0; let d1 := d 1; let d2 := d 2; let d3 := d 3
  let g01 := G_int 0 1; let g02 := G_int 0 2; let g03 := G_int 0 3
  let g12 := G_int 1 2; let g13 := G_int 1 3; let g23 := G_int 2 3
  let M := gram4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  have hG : ∀ i j : Fin 4, ⟪v i, v j⟫_ℝ = (M i j : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, gram4, Fin.isValue, d0, d1, d2, d3, g01, g02, g03, g12, g13, g23]
    all_goals first
      | exact hd_eq _
      | exact hG_int _ _
      | (rw [real_inner_comm]; exact hG_int _ _)
  -- Verify all hypotheses of valid_gram4_isOneOfSix!
  have hv_ne0 : ∀ i : Fin 4, v i ≠ 0 := fun i => hvI.ne_zero i
  have hd_prop : ∀ i : Fin 4, 4 ≤ d i ∧ Even (d i) ∧ d i ≠ 8 := by
    intro i
    refine ⟨?_, ⟨k₀ (σ i), by dsimp only [d]; omega⟩, ?_⟩
    · have hge := norm_sq_ge_four L heven hroot (hvL i) (hv_ne0 i)
      rw [hd_eq i] at hge
      have hge' : ((4 : ℤ) : ℝ) ≤ (d i : ℝ) := by push_cast; linarith
      exact Int.cast_le.mp hge'
    · intro h8
      apply no_norm_eight L heven hroot hcov (hvL i)
      rw [hd_eq i, h8]; norm_num
  have hsort : d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 := by
    have hm := Tuple.monotone_sort (fun i : Fin 4 => k₀ i)
    have h01 : k₀ (σ 0) ≤ k₀ (σ 1) := hm (by decide)
    have h12 : k₀ (σ 1) ≤ k₀ (σ 2) := hm (by decide)
    have h23 : k₀ (σ 2) ≤ k₀ (σ 3) := hm (by decide)
    refine ⟨by dsimp only [d0, d1, d]; omega, by dsimp only [d1, d2, d]; omega,
      by dsimp only [d2, d3, d]; omega⟩
  have hg_bounds : ∀ i j : Fin 4, i ≠ j →
      0 ≤ M i j ∧ 2 * M i j ≤ d i + d j - 4 := by
    intro i j hij
    have hadd : 2 * ⟪v i + v j, c⟫_ℝ ≤ ⟪v i + v j, v i + v j⟫_ℝ :=
      hempty_lin _ (L.add_mem (hvL i) (hvL j))
    rw [inner_add_left, mul_add, h2vc i, h2vc j, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (v i) (v j), hG i j] at hadd
    have hlo : 0 ≤ M i j := by
      have hloR : ((0 : ℤ) : ℝ) ≤ (M i j : ℝ) := by push_cast; linarith
      exact Int.cast_le.mp hloR
    have hne : v i - v j ≠ 0 := by
      intro h0
      have heq : v i = v j := sub_eq_zero.mp h0
      exact hij (hvI.injective heq)
    have hsub := norm_sq_ge_four L heven hroot (L.sub_mem (hvL i) (hvL j)) hne
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (v i) (v j),
      hd_eq i, hd_eq j, hG i j] at hsub
    have hhi : 2 * M i j ≤ d i + d j - 4 := by
      have hhiR : ((2 * M i j : ℤ) : ℝ) ≤ ((d i + d j - 4 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_le.mp hhiR
    exact ⟨hlo, hhi⟩
  -- Barycenter excess bound: sum_{0<=i<j<=4} ||v_i - v_j||^2 <= 25 * ||c||^2 < 50
  have hexc : (d0 - 4) + (d1 - 4) + (d2 - 4) + (d3 - 4) +
      (d0 + d1 - 2 * g01 - 4) + (d0 + d2 - 2 * g02 - 4) + (d0 + d3 - 2 * g03 - 4) +
      (d1 + d2 - 2 * g12 - 4) + (d1 + d3 - 2 * g13 - 4) + (d2 + d3 - 2 * g23 - 4) ≤ 8 := by
    let svec : (Euc n) := (v 0 - c) + (v 1 - c) + (v 2 - c) + (v 3 - c) + (0 - c)
    have hs0 : 0 ≤ ⟪svec, svec⟫_ℝ := real_inner_self_nonneg
    have hsid : ⟪svec, svec⟫_ℝ +
        (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖v 3‖ ^ 2 +
         ‖v 0 - v 1‖ ^ 2 + ‖v 0 - v 2‖ ^ 2 + ‖v 0 - v 3‖ ^ 2 +
         ‖v 1 - v 2‖ ^ 2 + ‖v 1 - v 3‖ ^ 2 + ‖v 2 - v 3‖ ^ 2) = 25 * ‖c‖ ^ 2 := by
      have h0c : 2 * ⟪v 0, c⟫_ℝ = ⟪v 0, v 0⟫_ℝ := h2vc 0
      have h1c : 2 * ⟪v 1, c⟫_ℝ = ⟪v 1, v 1⟫_ℝ := h2vc 1
      have h2c : 2 * ⟪v 2, c⟫_ℝ = ⟪v 2, v 2⟫_ℝ := h2vc 2
      have h3c : 2 * ⟪v 3, c⟫_ℝ = ⟪v 3, v 3⟫_ℝ := h2vc 3
      simp only [svec, zero_sub, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_neg_left, inner_neg_right]
      have hc0 : ⟪c, v 0⟫_ℝ = ⟪v 0, c⟫_ℝ := real_inner_comm _ _
      have hc1 : ⟪c, v 1⟫_ℝ = ⟪v 1, c⟫_ℝ := real_inner_comm _ _
      have hc2' : ⟪c, v 2⟫_ℝ = ⟪v 2, c⟫_ℝ := real_inner_comm _ _
      have hc3 : ⟪c, v 3⟫_ℝ = ⟪v 3, c⟫_ℝ := real_inner_comm _ _
      have hr10 : ⟪v 1, v 0⟫_ℝ = ⟪v 0, v 1⟫_ℝ := real_inner_comm _ _
      have hr20 : ⟪v 2, v 0⟫_ℝ = ⟪v 0, v 2⟫_ℝ := real_inner_comm _ _
      have hr30 : ⟪v 3, v 0⟫_ℝ = ⟪v 0, v 3⟫_ℝ := real_inner_comm _ _
      have hr21 : ⟪v 2, v 1⟫_ℝ = ⟪v 1, v 2⟫_ℝ := real_inner_comm _ _
      have hr31 : ⟪v 3, v 1⟫_ℝ = ⟪v 1, v 3⟫_ℝ := real_inner_comm _ _
      have hr32 : ⟪v 3, v 2⟫_ℝ = ⟪v 2, v 3⟫_ℝ := real_inner_comm _ _
      linarith
    have hsum_eq :
        (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖v 3‖ ^ 2 +
         ‖v 0 - v 1‖ ^ 2 + ‖v 0 - v 2‖ ^ 2 + ‖v 0 - v 3‖ ^ 2 +
         ‖v 1 - v 2‖ ^ 2 + ‖v 1 - v 3‖ ^ 2 + ‖v 2 - v 3‖ ^ 2) =
        ((d0 + d1 + d2 + d3 + (d0 + d1 - 2 * g01) + (d0 + d2 - 2 * g02) + (d0 + d3 - 2 * g03) +
          (d1 + d2 - 2 * g12) + (d1 + d3 - 2 * g13) + (d2 + d3 - 2 * g23) : ℤ) : ℝ) := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
      rw [real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2), real_inner_comm (v 0) (v 3),
        real_inner_comm (v 1) (v 2), real_inner_comm (v 1) (v 3), real_inner_comm (v 2) (v 3)]
      rw [hG 0 0, hG 1 1, hG 2 2, hG 3 3, hG 0 1, hG 0 2, hG 0 3, hG 1 2, hG 1 3, hG 2 3]
      simp only [M, gram4, Fin.isValue]; push_cast; ring
    have hlt50 : ((d0 + d1 + d2 + d3 + (d0 + d1 - 2 * g01) + (d0 + d2 - 2 * g02) +
        (d0 + d3 - 2 * g03) + (d1 + d2 - 2 * g12) + (d1 + d3 - 2 * g13) +
        (d2 + d3 - 2 * g23) : ℤ) : ℝ) < ((50 : ℤ) : ℝ) := by
      rw [← hsum_eq]; norm_num; linarith
    have hlt50_int : d0 + d1 + d2 + d3 + (d0 + d1 - 2 * g01) + (d0 + d2 - 2 * g02) +
        (d0 + d3 - 2 * g03) + (d1 + d2 - 2 * g12) + (d1 + d3 - 2 * g13) +
        (d2 + d3 - 2 * g23) < 50 := Int.cast_lt.mp hlt50
    rcases (hd_prop 0).2.1 with ⟨a0, ha0⟩
    rcases (hd_prop 1).2.1 with ⟨a1, ha1⟩
    rcases (hd_prop 2).2.1 with ⟨a2, ha2⟩
    rcases (hd_prop 3).2.1 with ⟨a3, ha3⟩
    dsimp only [d0, d1, d2, d3] at hlt50_int ⊢
    omega
  -- det4 > 0 and quadAdjDiag < 8 * det4
  have hdet : 0 < det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 :=
    pos_det4_of_linIndep v hvI d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 hG
  have hqd : quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 <
      8 * det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 := by
    let adj := adj4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
    let detV := det4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
    let α : Fin 4 → ℤ := fun j => ∑ i : Fin 4, adj j i * M i i
    let z : (Euc n) := ∑ j : Fin 4, (α j : ℝ) • v j
    have hq_def : quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 = ∑ j : Fin 4, M j j * α j := by
      simp only [quadAdjDiag, α, adj, M, Fin.sum_univ_four, Fin.isValue, gram4, adj4]
      ring
    have h2zc : 2 * ⟪z, c⟫_ℝ = (quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ) := by
      rw [hq_def]
      simp only [z, sum_inner, inner_smul_left, conj_trivial, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : 2 * ((α j : ℝ) * ⟪v j, c⟫_ℝ) = (α j : ℝ) * (2 * ⟪v j, c⟫_ℝ) := by ring
      rw [h1, h2vc j, hG j j]; ring
    have hzz : ⟪z, z⟫_ℝ = (detV : ℝ) * (quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ) := by
      rw [hq_def]
      have hMsym : ∀ i j : Fin 4, M i j = M j i := by
        intro i j; fin_cases i <;> fin_cases j <;> rfl
      have h1 : ⟪z, z⟫_ℝ = ∑ j : Fin 4, (α j : ℝ) * ∑ k : Fin 4, (α k : ℝ) * (M j k : ℝ) := by
        simp only [z, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial, hG,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hMsym k j]
      rw [h1]
      have hrow : ∀ j : Fin 4, ∑ k : Fin 4, (α k : ℝ) * (M j k : ℝ) = (detV : ℝ) * (M j j : ℝ) := by
        intro j
        have hint : ∑ k : Fin 4, α k * M j k = detV * M j j := by
          calc ∑ k : Fin 4, α k * M j k
              = ∑ k : Fin 4, (∑ i : Fin 4, adj k i * M i i) * M j k := rfl
            _ = ∑ k : Fin 4, ∑ i : Fin 4, (M j k * adj k i) * M i i := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin 4, (∑ k : Fin 4, M j k * adj k i) * M i i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
            _ = ∑ i : Fin 4, (if j = i then detV else 0) * M i i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [gram4_mul_adj4]
            _ = detV * M j j := by simp
        have hcast : ((∑ k : Fin 4, α k * M j k : ℤ) : ℝ) = ((detV * M j j : ℤ) : ℝ) :=
          congrArg Int.cast hint
        simpa only [Int.cast_sum, Int.cast_mul] using hcast
      simp_rw [hrow]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ ‖(2 * (detV : ℝ)) • c - z‖ ^ 2 := sq_nonneg _
    have hexp : ‖(2 * (detV : ℝ)) • c - z‖ ^ 2 =
        (detV : ℝ) * (4 * (detV : ℝ) * ‖c‖ ^ 2 -
          (quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ)) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm z c, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      rw [hzz]
      have hmul : 2 * (detV : ℝ) * ⟪z, c⟫_ℝ =
          (detV : ℝ) * (quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ) := by
        rw [← h2zc]; ring
      linarith
    rw [hexp] at hnn
    have hdetR : (0 : ℝ) < (detV : ℝ) := Int.cast_pos.mpr hdet
    have hle : (quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ) ≤
        4 * (detV : ℝ) * ‖c‖ ^ 2 := by nlinarith
    have hlt : (quadAdjDiag d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℝ) <
        ((8 * detV : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact Int.cast_lt.mp hlt
  -- Killer conditions on all p ∈ killerList
  have hkill : ∀ p ∈ killerList,
      let nrm := evalQuad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p.1 p.2.1 p.2.2.1 p.2.2.2
      let cd := p.1 * d0 + p.2.1 * d1 + p.2.2.1 * d2 + p.2.2.2 * d3
      4 ≤ nrm ∧ nrm ≠ 8 ∧ cd ≤ nrm := by
    intro p hp
    let w : (Euc n) := (p.1 : ℝ) • v 0 + (p.2.1 : ℝ) • v 1 + (p.2.2.1 : ℝ) • v 2 + (p.2.2.2 : ℝ) • v 3
    have hwL : w ∈ L := by
      have hsmul : ∀ (a : ℤ) (i : Fin 4), (a : ℝ) • v i ∈ L := fun a i => by
        rw [Int.cast_smul_eq_zsmul]
        exact L.smul_mem a (hvL i)
      exact L.add_mem (L.add_mem (L.add_mem (hsmul p.1 0) (hsmul p.2.1 1))
        (hsmul p.2.2.1 2)) (hsmul p.2.2.2 3)
    have hne : w ≠ 0 := by
      intro h0
      let coeff : Fin 4 → ℝ
        | 0 => (p.1 : ℝ)
        | 1 => (p.2.1 : ℝ)
        | 2 => (p.2.2.1 : ℝ)
        | 3 => (p.2.2.2 : ℝ)
      have hcomb : ∑ i : Fin 4, coeff i • v i = 0 := by
        simpa only [Fin.sum_univ_four, Fin.isValue, coeff, w] using h0
      have hall0 := Fintype.linearIndependent_iff.mp hvI coeff hcomb
      have hp0 : p.1 = 0 := Int.cast_eq_zero.mp (hall0 0)
      have hp1 : p.2.1 = 0 := Int.cast_eq_zero.mp (hall0 1)
      have hp2 : p.2.2.1 = 0 := Int.cast_eq_zero.mp (hall0 2)
      have hp3 : p.2.2.2 = 0 := Int.cast_eq_zero.mp (hall0 3)
      simp only [killerList, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hp0 (by decide) | exact absurd hp1 (by decide)
    have hww : ⟪w, w⟫_ℝ = (evalQuad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) := by
      simp only [w, evalQuad, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hG, M, gram4, Fin.isValue]
      push_cast; ring
    have h2wc : 2 * ⟪w, c⟫_ℝ = ((p.1 * d0 + p.2.1 * d1 + p.2.2.1 * d2 + p.2.2.2 * d3 : ℤ) : ℝ) := by
      simp only [w, inner_add_left, inner_smul_left, conj_trivial]
      have h0' : 2 * ((p.1 : ℝ) * ⟪v 0, c⟫_ℝ) = (p.1 : ℝ) * (d0 : ℝ) := by
        calc 2 * ((p.1 : ℝ) * ⟪v 0, c⟫_ℝ) = (p.1 : ℝ) * (2 * ⟪v 0, c⟫_ℝ) := by ring
          _ = (p.1 : ℝ) * (d0 : ℝ) := by rw [h2vc 0, hd_eq 0]
      have h1' : 2 * ((p.2.1 : ℝ) * ⟪v 1, c⟫_ℝ) = (p.2.1 : ℝ) * (d1 : ℝ) := by
        calc 2 * ((p.2.1 : ℝ) * ⟪v 1, c⟫_ℝ) = (p.2.1 : ℝ) * (2 * ⟪v 1, c⟫_ℝ) := by ring
          _ = (p.2.1 : ℝ) * (d1 : ℝ) := by rw [h2vc 1, hd_eq 1]
      have h2' : 2 * ((p.2.2.1 : ℝ) * ⟪v 2, c⟫_ℝ) = (p.2.2.1 : ℝ) * (d2 : ℝ) := by
        calc 2 * ((p.2.2.1 : ℝ) * ⟪v 2, c⟫_ℝ) = (p.2.2.1 : ℝ) * (2 * ⟪v 2, c⟫_ℝ) := by ring
          _ = (p.2.2.1 : ℝ) * (d2 : ℝ) := by rw [h2vc 2, hd_eq 2]
      have h3' : 2 * ((p.2.2.2 : ℝ) * ⟪v 3, c⟫_ℝ) = (p.2.2.2 : ℝ) * (d3 : ℝ) := by
        calc 2 * ((p.2.2.2 : ℝ) * ⟪v 3, c⟫_ℝ) = (p.2.2.2 : ℝ) * (2 * ⟪v 3, c⟫_ℝ) := by ring
          _ = (p.2.2.2 : ℝ) * (d3 : ℝ) := by rw [h2vc 3, hd_eq 3]
      push_cast; linarith
    refine ⟨?_, ?_, ?_⟩
    · have hge := norm_sq_ge_four L heven hroot hwL hne
      rw [hww] at hge
      have hge' : ((4 : ℤ) : ℝ) ≤
          (evalQuad d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) := by
        push_cast; linarith
      exact Int.cast_le.mp hge'
    · intro h8
      apply no_norm_eight L heven hroot hcov hwL
      rw [hww, h8]; norm_num
    · have he := hempty_lin w hwL
      rw [h2wc, hww] at he
      exact Int.cast_le.mp he
  -- Apply exact 294-case classification!
  have hsix : isOneOfSix d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 = true :=
    valid_gram4_isOneOfSix (hd_prop 0) (hd_prop 1) (hd_prop 2) (hd_prop 3) hsort
      (hg_bounds 0 1 (by decide)).1 (hg_bounds 0 1 (by decide)).2
      (hg_bounds 0 2 (by decide)).1 (hg_bounds 0 2 (by decide)).2
      (hg_bounds 0 3 (by decide)).1 (hg_bounds 0 3 (by decide)).2
      (hg_bounds 1 2 (by decide)).1 (hg_bounds 1 2 (by decide)).2
      (hg_bounds 1 3 (by decide)).1 (hg_bounds 1 3 (by decide)).2
      (hg_bounds 2 3 (by decide)).1 (hg_bounds 2 3 (by decide)).2
      hexc hdet hqd hkill
  -- Reduce each of the 6 survivors to G_81 and invoke kill_G81!
  unfold isOneOfSix at hsix
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc] at hsix
  have hvv : ∀ i j : Fin 4, ⟪v i, v j⟫_ℝ = (M i j : ℝ) := hG
  rcases hsix with
    ⟨hd0e, hd1e, hd2e, hd3e,
      ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5, h6⟩⟩ |
    ⟨hd0e, hd1e, hd2e, hd3e,
      ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5, h6⟩⟩
  · -- Case 1: (4,4,4,4), (1,2,2,2,2,1) -> (v0, v1, v2, v3)
    exact kill_G81 L heven hroot hcov (v 0) (v 1) (v 2) (v 3)
      (hvL 0) (hvL 1) (hvL 2) (hvL 3)
      (by rw [hvv 0 0]; simp [M, gram4, hd0e])
      (by rw [hvv 1 1]; simp [M, gram4, hd1e])
      (by rw [hvv 2 2]; simp [M, gram4, hd2e])
      (by rw [hvv 3 3]; simp [M, gram4, hd3e])
      (by rw [hvv 0 1]; simp [M, gram4, h1])
      (by rw [hvv 0 2]; simp [M, gram4, h2])
      (by rw [hvv 0 3]; simp [M, gram4, h3])
      (by rw [hvv 1 2]; simp [M, gram4, h4])
      (by rw [hvv 1 3]; simp [M, gram4, h5])
      (by rw [hvv 2 3]; simp [M, gram4, h6])
  · -- Case 2: (4,4,4,4), (2,1,2,2,1,2) -> (v0, v2, v1, v3)
    exact kill_G81 L heven hroot hcov (v 0) (v 2) (v 1) (v 3)
      (hvL 0) (hvL 2) (hvL 1) (hvL 3)
      (by rw [hvv 0 0]; simp [M, gram4, hd0e])
      (by rw [hvv 2 2]; simp [M, gram4, hd2e])
      (by rw [hvv 1 1]; simp [M, gram4, hd1e])
      (by rw [hvv 3 3]; simp [M, gram4, hd3e])
      (by rw [hvv 0 2]; simp [M, gram4, h2])
      (by rw [hvv 0 1]; simp [M, gram4, h1])
      (by rw [hvv 0 3]; simp [M, gram4, h3])
      (by rw [hvv 2 1]; simp [M, gram4, h4])
      (by rw [hvv 2 3]; simp [M, gram4, h6])
      (by rw [hvv 1 3]; simp [M, gram4, h5])
  · -- Case 3: (4,4,4,4), (2,2,1,1,2,2) -> (v0, v3, v1, v2)
    exact kill_G81 L heven hroot hcov (v 0) (v 3) (v 1) (v 2)
      (hvL 0) (hvL 3) (hvL 1) (hvL 2)
      (by rw [hvv 0 0]; simp [M, gram4, hd0e])
      (by rw [hvv 3 3]; simp [M, gram4, hd3e])
      (by rw [hvv 1 1]; simp [M, gram4, hd1e])
      (by rw [hvv 2 2]; simp [M, gram4, hd2e])
      (by rw [hvv 0 3]; simp [M, gram4, h3])
      (by rw [hvv 0 1]; simp [M, gram4, h1])
      (by rw [hvv 0 2]; simp [M, gram4, h2])
      (by rw [hvv 3 1]; simp [M, gram4, h5])
      (by rw [hvv 3 2]; simp [M, gram4, h6])
      (by rw [hvv 1 2]; simp [M, gram4, h4])
  · -- Case 4: (4,4,4,6), (1,2,3,2,3,3) -> (v0, v1, v2, v0 + v1 - v3)
    exact kill_G81 L heven hroot hcov (v 0) (v 1) (v 2) (v 0 + v 1 - v 3)
      (hvL 0) (hvL 1) (hvL 2) (L.sub_mem (L.add_mem (hvL 0) (hvL 1)) (hvL 3))
      (by rw [hvv 0 0]; simp [M, gram4, hd0e])
      (by rw [hvv 1 1]; simp [M, gram4, hd1e])
      (by rw [hvv 2 2]; simp [M, gram4, hd2e])
      (by simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hvv, M, gram4,
            hd0e, hd1e, hd3e, h1, h3, h5]; norm_num)
      (by rw [hvv 0 1]; simp [M, gram4, h1])
      (by rw [hvv 0 2]; simp [M, gram4, h2])
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, hd0e, h1, h3]; norm_num)
      (by rw [hvv 1 2]; simp [M, gram4, h4])
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, hd1e, h1, h5]; norm_num)
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, h2, h4, h6]; norm_num)
  · -- Case 5: (4,4,4,6), (2,1,3,2,3,3) -> (v0, v2, v1, v0 + v2 - v3)
    exact kill_G81 L heven hroot hcov (v 0) (v 2) (v 1) (v 0 + v 2 - v 3)
      (hvL 0) (hvL 2) (hvL 1) (L.sub_mem (L.add_mem (hvL 0) (hvL 2)) (hvL 3))
      (by rw [hvv 0 0]; simp [M, gram4, hd0e])
      (by rw [hvv 2 2]; simp [M, gram4, hd2e])
      (by rw [hvv 1 1]; simp [M, gram4, hd1e])
      (by simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hvv, M, gram4,
            hd0e, hd2e, hd3e, h2, h3, h6]; norm_num)
      (by rw [hvv 0 2]; simp [M, gram4, h2])
      (by rw [hvv 0 1]; simp [M, gram4, h1])
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, hd0e, h2, h3]; norm_num)
      (by rw [hvv 2 1]; simp [M, gram4, h4])
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, hd2e, h2, h6]; norm_num)
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, h1, h4, h5]; norm_num)
  · -- Case 6: (4,4,4,6), (2,2,3,1,3,3) -> (v1, v2, v0, v1 + v2 - v3)
    exact kill_G81 L heven hroot hcov (v 1) (v 2) (v 0) (v 1 + v 2 - v 3)
      (hvL 1) (hvL 2) (hvL 0) (L.sub_mem (L.add_mem (hvL 1) (hvL 2)) (hvL 3))
      (by rw [hvv 1 1]; simp [M, gram4, hd1e])
      (by rw [hvv 2 2]; simp [M, gram4, hd2e])
      (by rw [hvv 0 0]; simp [M, gram4, hd0e])
      (by simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hvv, M, gram4,
            hd1e, hd2e, hd3e, h4, h5, h6]; norm_num)
      (by rw [hvv 1 2]; simp [M, gram4, h4])
      (by rw [hvv 1 0]; simp [M, gram4, h1])
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, hd1e, h4, h5]; norm_num)
      (by rw [hvv 2 0]; simp [M, gram4, h2])
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, hd2e, h4, h6]; norm_num)
      (by simp only [inner_sub_right, inner_add_right, hvv, M, gram4, h1, h2, h3]; norm_num)

end Lattice

end Mo98322Proof

theorem OMA.solution : type_of% @OMA.S_mo_98322.main := by
  intro n hn L _ _ heven ⟨r, hr, hcov⟩
  by_contra hno
  push Not at hno
  have hcov' : ∀ x : EuclideanSpace ℝ (Fin n), ∃ w ∈ L, ‖x - w‖ ^ 2 < 2 := by
    intro x
    obtain ⟨w, hw, hle⟩ := hcov x
    refine ⟨w, hw, ?_⟩
    rw [dist_eq_norm] at hle
    have hlt : ‖x - w‖ < Real.sqrt 2 := lt_of_le_of_lt hle hr
    have hsq : ‖x - w‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  exact Mo98322Proof.main_contradiction hn L heven hno hcov'
