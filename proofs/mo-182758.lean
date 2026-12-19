import OMAStatements.S_mo_182758
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #192591 by xor2k.

/-!
Proof for mo-182758. The theorem is reduced to the lemmas below (support-function test for
enclosure, reflection to the midpoint center, vertex reduction, the explicit cheap enclosure, and
existence of a minimizer by compactness, using an entry bound from the spectral theorem).

Notation: F = fuzzy o r M R, ell c P = (x - c)' P^-1 (x - c) at most 1, h(u) = u.c + sqrt(u' P u) is the
support function of ell c P (P positive definite).
-/

namespace OMA.P_mo_182758

open Matrix OMA.S_mo_182758

variable {n : ℕ}

lemma qform_nonneg_inv (P : Mat n) (hP : P.PosDef) (w : Vec n) : 0 ≤ qform P⁻¹ w := by
  have := hP.inv.posSemidef.dotProduct_mulVec_nonneg w
  simpa [qform] using this

lemma inv_mulVec_mulVec (P : Mat n) (hP : P.PosDef) (u : Vec n) : P⁻¹ *ᵥ (P *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
    Matrix.one_mulVec]

lemma mulVec_dot_inv (P : Mat n) (hP : P.PosDef) (u w : Vec n) :
    (P *ᵥ u) ⬝ᵥ (P⁻¹ *ᵥ w) = u ⬝ᵥ w := by
  have hT : Pᵀ = P := by
    have := hP.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), Matrix.one_mulVec,
    dotProduct_comm]

/-- Cauchy-Schwarz for the pair of forms P and P^-1. -/
lemma cs (P : Mat n) (hP : P.PosDef) (u w : Vec n) :
    (u ⬝ᵥ w) ^ 2 ≤ qform P u * qform P⁻¹ w := by
  by_cases hu : u = 0
  · subst hu; simp [qform]
  have ha : 0 < qform P u := by
    have := hP.dotProduct_mulVec_pos hu
    simpa [qform] using this
  set a := qform P u
  set t := (u ⬝ᵥ w) / a
  have h0 := qform_nonneg_inv P hP (w - t • (P *ᵥ u))
  have hsymm : (P⁻¹ *ᵥ (P *ᵥ u)) = u := inv_mulVec_mulVec P hP u
  have e1 : qform P⁻¹ (w - t • (P *ᵥ u)) =
      qform P⁻¹ w - 2 * t * (u ⬝ᵥ w) + t ^ 2 * a := by
    have c1 := mulVec_dot_inv P hP u w
    have c2 : w ⬝ᵥ (P⁻¹ *ᵥ (P *ᵥ u)) = u ⬝ᵥ w := by rw [hsymm, dotProduct_comm]
    have c3 : (P *ᵥ u) ⬝ᵥ (P⁻¹ *ᵥ (P *ᵥ u)) = a := by
      rw [hsymm, dotProduct_comm]; rfl
    simp only [qform, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, c1, c2, c3]
    ring
  rw [e1] at h0
  have ht : t * a = u ⬝ᵥ w := by simp only [t]; field_simp
  nlinarith [ht]

lemma cs_sqrt (P : Mat n) (hP : P.PosDef) (u w : Vec n) (hw : qform P⁻¹ w ≤ 1) :
    u ⬝ᵥ w ≤ Real.sqrt (qform P u) := by
  have h := cs P hP u w
  have hpu : 0 ≤ qform P u := by
    have := hP.posSemidef.dotProduct_mulVec_nonneg u
    simpa [qform] using this
  have h2 : (u ⬝ᵥ w) ^ 2 ≤ qform P u := by
    calc (u ⬝ᵥ w) ^ 2 ≤ qform P u * qform P⁻¹ w := h
      _ ≤ qform P u * 1 := by gcongr
      _ = qform P u := mul_one _
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

lemma box_bound (o r : Vec n) (c u : Vec n) (hc : c ∈ centerBox o r) :
    u ⬝ᵥ c ≤ u ⬝ᵥ o + boxRadius r u := by
  have : u ⬝ᵥ c - u ⬝ᵥ o ≤ boxRadius r u := by
    rw [← dotProduct_sub]
    unfold boxRadius dotProduct
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hc i
    calc u i * (c - o) i ≤ |u i * (c - o) i| := le_abs_self _
      _ = |u i| * |c i - o i| := by rw [abs_mul]; rfl
      _ ≤ |u i| * r i := by gcongr
      _ = r i * |u i| := mul_comm _ _
  linarith

/-- the signed center maximizing u over the center box -/
noncomputable def cstar (o r u : Vec n) : Vec n := fun i => o i + if 0 ≤ u i then r i else -r i

lemma cstar_mem (o r u : Vec n) (hr : ∀ i, 0 ≤ r i) : cstar o r u ∈ centerBox o r := by
  intro i
  unfold cstar
  split_ifs <;> simp [abs_of_nonneg (hr i)]

lemma cstar_dot (o r u : Vec n) (hr : ∀ i, 0 ≤ r i) :
    u ⬝ᵥ cstar o r u = u ⬝ᵥ o + boxRadius r u := by
  unfold cstar boxRadius dotProduct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

lemma qform_nonneg (P : Mat n) (hP : P.PosDef) (u : Vec n) : 0 ≤ qform P u := by
  have := hP.posSemidef.dotProduct_mulVec_nonneg u
  simpa [qform] using this

lemma qform_inv_eq (L : Mat n) (hL : L.PosDef) (v : Vec n) : qform L (L⁻¹ *ᵥ v) = qform L⁻¹ v := by
  unfold qform
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hL.isUnit),
    Matrix.one_mulVec, dotProduct_comm]

lemma encloses_iff (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (b : Vec n) (L : Mat n)
    (hL : L.PosDef) :
    encloses o r M R b L ↔ ∀ (u : Vec n) (P : Mat n), P ∈ shapeBox M R →
      dotProduct u o + boxRadius r u + Real.sqrt (qform P u) ≤
        dotProduct u b + Real.sqrt (qform L u) := by
  constructor
  · intro h u P hP
    by_cases hu : u = 0
    · subst hu; simp [qform, boxRadius]
    have ha : 0 < qform P u := by
      have := hP.1.dotProduct_mulVec_pos hu
      simpa [qform] using this
    set a := qform P u
    set x := cstar o r u + (Real.sqrt a)⁻¹ • (P *ᵥ u)
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hx : x ∈ fuzzy o r M R := by
      refine ⟨cstar o r u, cstar_mem o r u hr, P, hP, ?_⟩
      show qform P⁻¹ (x - cstar o r u) ≤ 1
      have e : x - cstar o r u = (Real.sqrt a)⁻¹ • (P *ᵥ u) := by simp [x]
      rw [e]
      unfold qform
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, inv_mulVec_mulVec P hP.1,
        dotProduct_comm]
      simp only [smul_eq_mul]
      have : (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']
      exact this.le
    have hxL := h hx
    have h1 := cs_sqrt L hL u (x - b) hxL
    have e2 : u ⬝ᵥ (x - b) = u ⬝ᵥ o + boxRadius r u + Real.sqrt a - u ⬝ᵥ b := by
      simp only [x, dotProduct_sub, dotProduct_add, dotProduct_smul, cstar_dot o r u hr, smul_eq_mul]
      have : (Real.sqrt a)⁻¹ * (u ⬝ᵥ (P *ᵥ u)) = Real.sqrt a := by
        change (Real.sqrt a)⁻¹ * a = Real.sqrt a
        rw [inv_mul_eq_div, Real.div_sqrt]
      rw [this]
    linarith
  · intro h x hx
    obtain ⟨c, hc, P, hP, hxP⟩ := hx
    show qform L⁻¹ (x - b) ≤ 1
    set v := x - b
    set u := L⁻¹ *ᵥ v
    set m := qform L⁻¹ v
    have hm0 : 0 ≤ m := qform_nonneg_inv L hL v
    have hmu : u ⬝ᵥ v = m := by simp only [u, m, qform]; rw [dotProduct_comm]
    have hLu : qform L u = m := qform_inv_eq L hL v
    have h1 := cs_sqrt P hP.1 u (x - c) hxP
    have h2 := box_bound o r c u hc
    have h3 := h u P hP
    have hv : u ⬝ᵥ v = u ⬝ᵥ (x - c) + u ⬝ᵥ c - u ⬝ᵥ b := by
      simp only [v, dotProduct_sub]; ring
    rw [hLu] at h3
    have hle : m ≤ Real.sqrt m := by linarith
    by_contra hcon
    push_neg at hcon
    have : Real.sqrt m < m := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

lemma directional_iff (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (L : Mat n)
    (hL : L.PosDef) : encloses o r M R o L ↔ directional r M R L := by
  rw [encloses_iff o r M R hr o L hL]
  constructor
  · intro h u P hP
    have := h u P hP
    linarith
  · intro h u P hP
    have := h u P hP
    linarith

/-- Reflection about o: an enclosure with center b gives one with center o and the same shape.
Proof from encloses_iff: apply it at u and at -u (boxRadius and qform are even in u), add. -/
lemma encloses_center (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (b : Vec n) (L : Mat n)
    (hL : L.PosDef) (h : encloses o r M R b L) : encloses o r M R o L := by
  rw [encloses_iff o r M R hr b L hL] at h
  rw [encloses_iff o r M R hr o L hL]
  intro u P hP
  have h1 := h u P hP
  have h2 := h (-u) P hP
  have e1 : boxRadius r (-u) = boxRadius r u := by simp [boxRadius]
  have e2 : qform P (-u) = qform P u := by simp [qform, Matrix.mulVec_neg]
  have e3 : qform L (-u) = qform L u := by simp [qform, Matrix.mulVec_neg]
  rw [e1, e2, e3] at h2
  simp only [neg_dotProduct] at h2
  linarith

/-- (proved) Off-center enclosures are not optimal. If ell c Q encloses F, Q positive definite and
c different from o, there is a positive definite Q' with ell o Q' enclosing F and det Q' < det Q.
Paper proof. With d = c - o and A = Q^-1, by encloses_center also ell (o - d) Q encloses F. For y = x - o,
(y - d)' A (y - d) at most 1 and (y + d)' A (y + d) at most 1 give y' A y at most 1 - d' A d =: k.
F contains a small ball around o (the nonempty shape box has a positive definite member and o is in the
center box), so k > 0; and d' A d > 0, so k < 1. Q' = k Q works: det Q' = k ^ n det Q < det Q (n at least 1
since d is not 0). -/
lemma qform_neg (A : Mat n) (v : Vec n) : qform A (-v) = qform A v := by
  simp [qform, Matrix.mulVec_neg]

lemma shrink (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (hne : (shapeBox M R).Nonempty)
    (c : Vec n) (Q : Mat n) (hQ : Q.PosDef) (h : encloses o r M R c Q) (hc : c ≠ o) :
    ∃ Q' : Mat n, Q'.PosDef ∧ encloses o r M R o Q' ∧ Q'.det < Q.det := by
  obtain ⟨P0, hP0⟩ := hne
  set d := c - o
  have hd : d ≠ 0 := sub_ne_zero.mpr hc
  set A := Q⁻¹
  have hA : A.PosDef := hQ.inv
  -- the reflection of a fuzzy point is fuzzy
  have refl : ∀ x ∈ fuzzy o r M R, (2 : ℝ) • o - x ∈ fuzzy o r M R := by
    rintro x ⟨c', hc', P, hP, hx⟩
    refine ⟨(2 : ℝ) • o - c', fun i => ?_, P, hP, ?_⟩
    · have := hc' i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show 2 * o i - c' i - o i = -(c' i - o i) by ring, abs_neg]
      exact this
    · show qform P⁻¹ ((2 : ℝ) • o - x - ((2 : ℝ) • o - c')) ≤ 1
      have : (2 : ℝ) • o - x - ((2 : ℝ) • o - c') = -(x - c') := by abel
      rw [this]
      have hx' : qform P⁻¹ (x - c') ≤ 1 := hx
      rw [qform_neg]; exact hx'
  -- key bound: for x fuzzy, (x - o)' A (x - o) + d' A d at most 1
  have key : ∀ x ∈ fuzzy o r M R, qform A (x - o) + qform A d ≤ 1 := by
    intro x hx
    have h1 : qform A (x - c) ≤ 1 := h hx
    have h2 : qform A ((2 : ℝ) • o - x - c) ≤ 1 := h (refl x hx)
    have e1 : x - c = (x - o) - d := by simp [d]
    have e2 : (2 : ℝ) • o - x - c = -((x - o) + d) := by
      simp only [d]; rw [two_smul]; abel
    rw [e1] at h1
    rw [e2] at h2
    have hT : Aᵀ = A := by
      have := hA.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have cross : (x - o) ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ (A *ᵥ (x - o)) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
    simp only [qform, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, sub_dotProduct,
      dotProduct_sub, add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg] at h1 h2 ⊢
    linarith
  set k := 1 - qform A d
  have hdA : 0 < qform A d := by
    have := hA.dotProduct_mulVec_pos hd
    simpa [qform] using this
  -- k > 0: use the fuzzy point o + t d with t = 1 / sqrt (d' P0^-1 d)
  have hk : 0 < k := by
    have hq0 : 0 < qform P0⁻¹ d := by
      have := hP0.1.inv.dotProduct_mulVec_pos hd
      simpa [qform] using this
    set t := (Real.sqrt (qform P0⁻¹ d))⁻¹
    have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hq0)
    have hmem : o + t • d ∈ fuzzy o r M R := by
      refine ⟨o, fun i => by simp [hr i], P0, hP0, ?_⟩
      show qform P0⁻¹ (o + t • d - o) ≤ 1
      rw [add_sub_cancel_left]
      have : qform P0⁻¹ (t • d) = t ^ 2 * qform P0⁻¹ d := by
        simp [qform, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; ring
      rw [this, inv_pow, Real.sq_sqrt hq0.le, inv_mul_cancel₀ hq0.ne']
    have := key _ hmem
    rw [add_sub_cancel_left] at this
    have e : qform A (t • d) = t ^ 2 * qform A d := by
      simp [qform, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; ring
    rw [e] at this
    have : 0 < t ^ 2 * qform A d := by positivity
    simp only [k]
    linarith
  have hk1 : k < 1 := by simp only [k]; linarith
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd (Subsingleton.elim d 0) hd
    · exact h0
  refine ⟨k • Q, hQ.smul hk, ?_, ?_⟩
  · intro x hx
    show qform (k • Q)⁻¹ (x - o) ≤ 1
    have hinv : (k • Q)⁻¹ = k⁻¹ • Q⁻¹ := by
      have := Matrix.inv_smul' Q (Units.mk0 k hk.ne') ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
      rw [Units.smul_def, Units.val_mk0] at this
      rw [this, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hqs : qform (k⁻¹ • Q⁻¹) (x - o) = k⁻¹ * qform A (x - o) := by
      simp [qform, Matrix.smul_mulVec, dotProduct_smul, A]
    rw [hinv, hqs]
    have := key x hx
    rw [inv_mul_le_iff₀ hk]
    simp only [k]
    linarith
  · rw [Matrix.det_smul, Fintype.card_fin]
    have hdet := hQ.det_pos
    have : k ^ n < 1 := pow_lt_one₀ hk.le hk1 hn.ne'
    nlinarith

/-- support inequality of a single contained ellipsoid -/
lemma support_of_subset (c' : Vec n) (S : Mat n) (hS : S.PosDef) (c : Vec n) (Q : Mat n)
    (hQ : Q.PosDef) (h : ell c' S ⊆ ell c Q) (u : Vec n) :
    u ⬝ᵥ c' + Real.sqrt (qform S u) ≤ u ⬝ᵥ c + Real.sqrt (qform Q u) := by
  by_cases hu : u = 0
  · subst hu; simp [qform]
  have ha : 0 < qform S u := by
    have := hS.dotProduct_mulVec_pos hu
    simpa [qform] using this
  set a := qform S u
  set x := c' + (Real.sqrt a)⁻¹ • (S *ᵥ u)
  have hx : x ∈ ell c' S := by
    show qform S⁻¹ (x - c') ≤ 1
    have e : x - c' = (Real.sqrt a)⁻¹ • (S *ᵥ u) := by simp [x]
    rw [e]
    unfold qform
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, inv_mulVec_mulVec S hS,
      dotProduct_comm]
    simp only [smul_eq_mul]
    have : (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']
    exact this.le
  have h1 := cs_sqrt Q hQ u (x - c) (h hx)
  have e2 : u ⬝ᵥ (x - c) = u ⬝ᵥ c' + Real.sqrt a - u ⬝ᵥ c := by
    simp only [x, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : (Real.sqrt a)⁻¹ * (u ⬝ᵥ (S *ᵥ u)) = Real.sqrt a := by
      change (Real.sqrt a)⁻¹ * a = Real.sqrt a
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [this]
  linarith

lemma qform_le_signed (M R : Mat n) (P : Mat n) (hP : ∀ i j, |P i j - M i j| ≤ R i j) (u : Vec n) :
    qform P u ≤ qform (signedShape M R (fun i => decide (0 ≤ u i))) u := by
  have e : qform (signedShape M R (fun i => decide (0 ≤ u i))) u - qform P u =
      ∑ i, ∑ j, (u i * (if decide (0 ≤ u i) = decide (0 ≤ u j) then R i j else -R i j) * u j
        - u i * (P i j - M i j) * u j) := by
    simp only [qform, signedShape, dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have : 0 ≤ qform (signedShape M R (fun i => decide (0 ≤ u i))) u - qform P u := by
    rw [e]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hb : u i * (P i j - M i j) * u j ≤ |u i| * |u j| * R i j := by
      calc u i * (P i j - M i j) * u j ≤ |u i * (P i j - M i j) * u j| := le_abs_self _
        _ = |u i| * |u j| * |P i j - M i j| := by rw [abs_mul, abs_mul]; ring
        _ ≤ |u i| * |u j| * R i j := by gcongr; exact hP i j
    have hs : u i * (if decide (0 ≤ u i) = decide (0 ≤ u j) then R i j else -R i j) * u j =
        |u i| * |u j| * R i j := by
      by_cases hi : 0 ≤ u i <;> by_cases hj : 0 ≤ u j <;> simp [hi, hj, abs_of_nonneg,
        abs_of_neg, lt_of_not_ge] <;> ring_nf
      all_goals first
        | (rw [abs_of_nonneg hi, abs_of_neg (lt_of_not_ge hj)]; ring)
        | (rw [abs_of_neg (lt_of_not_ge hi), abs_of_nonneg hj]; ring)
        | (rw [abs_of_neg (lt_of_not_ge hi), abs_of_neg (lt_of_not_ge hj)]; ring)
        | (rw [abs_of_nonneg hi, abs_of_nonneg hj]; ring)
    linarith
  linarith

lemma vertex (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j)
    (hM : M.IsHermitian) (hsym : ∀ i j, R i j = R j i)
    (hS : ∀ s : Fin n → Bool, (signedShape M R s).PosDef) (c : Vec n) (Q : Mat n) (hQ : Q.PosDef) :
    encloses o r M R c Q ↔
      ∀ s : Fin n → Bool, ell (signedCenter o r s) (signedShape M R s) ⊆ ell c Q := by
  constructor
  · intro h s x hx
    refine h ⟨signedCenter o r s, fun i => ?_, signedShape M R s, ⟨hS s, fun i j => ?_⟩, hx⟩
    · unfold signedCenter; split_ifs <;> simp [abs_of_nonneg (hr i)]
    · unfold signedShape; split_ifs <;> simp [abs_of_nonneg (hR i j)]
  · intro h
    rw [encloses_iff o r M R hr c Q hQ]
    intro u P hP
    set s : Fin n → Bool := fun i => decide (0 ≤ u i)
    have h1 := support_of_subset _ _ (hS s) c Q hQ (h s) u
    have h2 : u ⬝ᵥ signedCenter o r s = u ⬝ᵥ o + boxRadius r u := by
      rw [← cstar_dot o r u hr]
      congr 1
      funext i
      simp [signedCenter, cstar, s]
    have h3 := qform_le_signed M R P hP.2 u
    have h4 := Real.sqrt_le_sqrt h3
    linarith

lemma qform_add (A B : Mat n) (u : Vec n) : qform (A + B) u = qform A u + qform B u := by
  simp [qform, Matrix.add_mulVec, dotProduct_add]

lemma qform_smul (c : ℝ) (A : Mat n) (u : Vec n) : qform (c • A) u = c * qform A u := by
  simp [qform, Matrix.smul_mulVec, dotProduct_smul]

lemma qform_diag (d : Vec n) (u : Vec n) : qform (diagonal d) u = ∑ i, d i * u i ^ 2 := by
  simp only [qform, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma qform_le_env (M R : Mat n) (hR : ∀ i j, 0 ≤ R i j) (hsym : ∀ i j, R i j = R j i)
    (P : Mat n) (hP : ∀ i j, |P i j - M i j| ≤ R i j) (u : Vec n) :
    qform P u ≤ qform (row_envelope M R) u := by
  unfold row_envelope
  rw [qform_add, qform_diag]
  have key : qform P u - qform M u ≤ ∑ i, ∑ j, R i j * (u i ^ 2 + u j ^ 2) / 2 := by
    have e : qform P u - qform M u = ∑ i, ∑ j, u i * (P i j - M i j) * u j := by
      simp only [qform, dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : u i * (P i j - M i j) * u j ≤ |u i| * |u j| * R i j := by
      calc u i * (P i j - M i j) * u j ≤ |u i * (P i j - M i j) * u j| := le_abs_self _
        _ = |u i| * |u j| * |P i j - M i j| := by rw [abs_mul, abs_mul]; ring
        _ ≤ |u i| * |u j| * R i j := by gcongr; exact hP i j
    have h2 : |u i| * |u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
    have h3 := mul_le_mul_of_nonneg_right h2 (hR i j)
    linarith
  have sw : ∑ i, ∑ j, R i j * (u i ^ 2 + u j ^ 2) / 2 = ∑ i, (∑ j, R i j) * u i ^ 2 := by
    have e1 : ∑ i, ∑ j, R i j * u j ^ 2 = ∑ i, ∑ j, R i j * u i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym]
    have e2 : ∑ i, ∑ j, R i j * (u i ^ 2 + u j ^ 2) / 2 =
        (∑ i, ∑ j, R i j * u i ^ 2 + ∑ i, ∑ j, R i j * u j ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e2, e1]
    simp only [Finset.sum_mul]
    ring
  linarith

lemma box_sq (r u : Vec n) (hr : ∀ i, 0 ≤ r i) :
    boxRadius r u ^ 2 ≤ (n : ℝ) * ∑ i, r i ^ 2 * u i ^ 2 := by
  unfold boxRadius
  calc (∑ i, r i * |u i|) ^ 2 ≤ (Finset.univ : Finset (Fin n)).card * ∑ i, (r i * |u i|) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (n : ℝ) * ∑ i, r i ^ 2 * u i ^ 2 := by simp [mul_pow, sq_abs]

lemma cheap (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j)
    (hM : M.IsHermitian) (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty)
    (β : ℝ) (hβ : 0 < β) :
    (cheapShape M R r β).PosDef ∧ encloses o r M R o (cheapShape M R r β) := by
  obtain ⟨P0, hP0, hP0b⟩ := hne
  have hdiag : ∀ u : Vec n, 0 ≤ ∑ i, r i ^ 2 * u i ^ 2 := fun u =>
    Finset.sum_nonneg fun i _ => by positivity
  have hq : ∀ u : Vec n, qform (cheapShape M R r β) u =
      (1 + β) * qform (row_envelope M R) u + ((1 + β⁻¹) * n) * ∑ i, r i ^ 2 * u i ^ 2 := by
    intro u
    unfold cheapShape
    rw [qform_add, qform_smul, qform_smul, qform_diag]
  have hPD : (cheapShape M R r β).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · unfold cheapShape row_envelope
      refine Matrix.IsHermitian.add ?_ ?_
      · exact (hM.add (Matrix.isHermitian_diagonal _)).smul (IsSelfAdjoint.all _)
      · exact (Matrix.isHermitian_diagonal _).smul (IsSelfAdjoint.all _)
    · have h0 : 0 < qform P0 u := by
        have := hP0.dotProduct_mulVec_pos hu
        simpa [qform] using this
      have h1 := qform_le_env M R hR hsym P0 hP0b u
      have h2 : 0 ≤ ((1 + β⁻¹) * n) * ∑ i, r i ^ 2 * u i ^ 2 := by
        have := hdiag u; positivity
      have h3 := hq u
      simp only [star_trivial]
      change 0 < qform (cheapShape M R r β) u
      nlinarith
  refine ⟨hPD, (directional_iff o r M R hr _ hPD).mpr fun u P hP => ?_⟩
  have hB0 : 0 ≤ boxRadius r u := Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (abs_nonneg _)
  have hPq := qform_nonneg P hP.1 u
  have h1 := qform_le_env M R hR hsym P hP.2 u
  have h2 := box_sq r u hr
  have hs := Real.sq_sqrt hPq
  have hs0 := Real.sqrt_nonneg (qform P u)
  apply Real.le_sqrt_of_sq_le
  rw [hq u]
  set A := boxRadius r u
  set B := Real.sqrt (qform P u)
  have key : (A + B) ^ 2 ≤ (1 + β⁻¹) * A ^ 2 + (1 + β) * B ^ 2 := by
    have h0 : 0 ≤ (β⁻¹ * A - B) ^ 2 * β := by positivity
    have e : (β⁻¹ * A - B) ^ 2 * β = β⁻¹ * A ^ 2 - 2 * A * B + β * B ^ 2 := by
      field_simp
      ring
    nlinarith
  have hβ' : 0 ≤ 1 + β⁻¹ := by positivity
  have k1 := mul_le_mul_of_nonneg_left h2 hβ'
  have k2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 + β)
  have k3 : (1 + β) * B ^ 2 = (1 + β) * qform P u := by rw [hs]
  calc (A + B) ^ 2 ≤ (1 + β⁻¹) * A ^ 2 + (1 + β) * B ^ 2 := key
    _ ≤ (1 + β⁻¹) * ((n : ℝ) * ∑ i, r i ^ 2 * u i ^ 2) + (1 + β) * qform (row_envelope M R) u := by
        linarith
    _ = _ := by ring

lemma qform_ge (r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (A P : Mat n) (hP : P ∈ shapeBox M R)
    (h : directional r M R A) (u : Vec n) : qform P u ≤ qform A u := by
  have h1 := h u P hP
  have hB0 : 0 ≤ boxRadius r u := Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (abs_nonneg _)
  have h2 : Real.sqrt (qform P u) ≤ Real.sqrt (qform A u) := by linarith
  have hPq := qform_nonneg P hP.1 u
  by_cases hu : u = 0
  · subst hu; simp [qform]
  have hPpos : 0 < qform P u := by
    have := hP.1.dotProduct_mulVec_pos hu
    simpa [qform] using this
  have hApos : 0 < qform A u := by
    have : 0 < Real.sqrt (qform A u) := lt_of_lt_of_le (Real.sqrt_pos.mpr hPpos) h2
    exact Real.sqrt_pos.mp this
  have := mul_self_le_mul_self (Real.sqrt_nonneg _) h2
  rwa [Real.mul_self_sqrt hPq, Real.mul_self_sqrt hApos.le] at this

lemma qform_two (A : Mat n) (i j : Fin n) (a b : ℝ) :
    qform A (Pi.single i a + Pi.single j b) =
      a * a * A i i + a * b * A i j + b * a * A j i + b * b * A j j := by
  simp only [qform, Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct, dotProduct_add,
    single_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply]
  ring

/-- A uniform lower bound of a positive definite quadratic form on Euclidean unit vectors. -/
lemma exists_lower (P0 : Mat n) (hP0 : P0.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → m ≤ qform P0 v.ofLp := by
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) => qform P0 v.ofLp := by
    unfold qform
    exact Continuous.dotProduct (by fun_prop) (Continuous.matrix_mulVec continuous_const (by fun_prop))
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).eq_empty_or_nonempty with he | hne'
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    have : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simpa using hv
    rw [he] at this
    exact absurd this (Set.notMem_empty v)
  · obtain ⟨v0, hv0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      hne' hcont.continuousOn
    refine ⟨qform P0 v0.ofLp, ?_, fun v hv => hmin (by simpa using hv)⟩
    have hne0 : v0.ofLp ≠ 0 := by
      intro h0
      have : v0 = 0 := by ext i; simpa using congrFun h0 i
      rw [this] at hv0
      simp at hv0
    simpa [qform] using hP0.dotProduct_mulVec_pos hne0

/-- Entry bound for the feasible set of the minimization. If A is symmetric, directional, and
det A at most D, then all entries of A are bounded by a constant depending only on the data and D.
Take P0 positive definite in the shape box. Directional gives u' P0 u at most u' A u, so every
eigenvalue of A (a Rayleigh quotient) is at least m > 0, a lower bound of u' P0 u on unit vectors.
With det A = product of eigenvalues at most D, each eigenvalue is at most D / m ^ (n - 1), so the
trace is at most n D / m ^ (n - 1), and |A i j| is at most (A i i + A j j) / 2, at most the trace. -/
lemma entry_bound (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (hne : (shapeBox M R).Nonempty)
    (D : ℝ) : ∃ B : ℝ, ∀ A : Mat n, (∀ i j, A i j = A j i) → directional r M R A → A.det ≤ D →
      ∀ i j, A i j ∈ Set.Icc (-B) B := by
  obtain ⟨P0, hP0⟩ := hne
  obtain ⟨m, hm0, hm⟩ := exists_lower P0 hP0.1
  refine ⟨(n : ℝ) * (D / m ^ (n - 1)), fun A hsymA hdir hdet => ?_⟩
  have hAH : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hsymA j i]
  have hge := qform_ge r M R hr A P0 hP0 hdir
  have hge0 : ∀ u, 0 ≤ qform A u := fun u => (qform_nonneg P0 hP0.1 u).trans (hge u)
  have hev : ∀ i, m ≤ hAH.eigenvalues i := by
    intro i
    rw [hAH.eigenvalues_eq]
    have h1 := hm (hAH.eigenvectorBasis i) (hAH.eigenvectorBasis.orthonormal.1 i)
    have h2 := hge (hAH.eigenvectorBasis i).ofLp
    simp only [qform] at h1 h2
    simpa using h1.trans h2
  have hdet' : ∏ i, hAH.eigenvalues i ≤ D := by
    have := hAH.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    linarith
  have hj : ∀ j, hAH.eigenvalues j ≤ D / m ^ (n - 1) := by
    intro j
    rw [le_div_iff₀ (pow_pos hm0 _)]
    calc hAH.eigenvalues j * m ^ (n - 1)
        = hAH.eigenvalues j * ∏ i ∈ Finset.univ.erase j, m := by
          simp [Finset.prod_const, Finset.card_erase_of_mem]
      _ ≤ hAH.eigenvalues j * ∏ i ∈ Finset.univ.erase j, hAH.eigenvalues i := by
          apply mul_le_mul_of_nonneg_left _ (hm0.le.trans (hev j))
          exact Finset.prod_le_prod (fun _ _ => hm0.le) (fun i _ => hev i)
      _ = ∏ i, hAH.eigenvalues i := Finset.mul_prod_erase _ _ (Finset.mem_univ j)
      _ ≤ D := hdet'
  have htr : A.trace ≤ (n : ℝ) * (D / m ^ (n - 1)) := by
    have h := hAH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [h]
    calc ∑ i, hAH.eigenvalues i ≤ ∑ _i : Fin n, D / m ^ (n - 1) :=
          Finset.sum_le_sum fun i _ => hj i
      _ = _ := by simp
  have hpm : ∀ i j, |A i j| ≤ (A i i + A j j) / 2 := by
    intro i j
    have h1 := hge0 (Pi.single i 1 + Pi.single j 1)
    have h2 := hge0 (Pi.single i 1 + Pi.single j (-1))
    rw [qform_two] at h1 h2
    have := hsymA i j
    rw [abs_le]
    constructor <;> linarith
  have hdiag : ∀ i, 0 ≤ A i i := fun i => by
    have := hpm i i
    have := abs_nonneg (A i i)
    linarith
  have hii : ∀ i, A i i ≤ (n : ℝ) * (D / m ^ (n - 1)) := fun i =>
    (Finset.single_le_sum (f := fun k => A k k) (fun k _ => hdiag k) (Finset.mem_univ i)).trans htr
  intro i j
  have h1 := hpm i j
  have h2 := hii i
  have h3 := hii j
  rw [Set.mem_Icc, ← abs_le]
  linarith

lemma exists_min (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j)
    (hM : M.IsHermitian) (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty) :
    ∃ Q : Mat n, Q.PosDef ∧ directional r M R Q ∧
      ∀ A : Mat n, A.PosDef → directional r M R A → Q.det ≤ A.det := by
  obtain ⟨hCpd, hCenc⟩ := cheap o r M R hr hR hM hsym hne 1 one_pos
  set C := cheapShape M R r 1
  have hCdir := (directional_iff o r M R hr C hCpd).mp hCenc
  obtain ⟨B, hB⟩ := entry_bound o r M R hr hne C.det
  obtain ⟨P0, hP0⟩ := hne
  let K : Set (Mat n) := {A | (∀ i j, A i j = A j i) ∧ directional r M R A ∧ A.det ≤ C.det}
  have hqc : ∀ u : Vec n, Continuous fun A : Mat n => qform A u := fun u =>
    Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id continuous_const)
  have hKc : IsClosed K := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · have e : {A : Mat n | ∀ i j, A i j = A j i} = ⋂ i, ⋂ j, {A : Mat n | A i j = A j i} := by
        ext A; simp
      show IsClosed {A : Mat n | ∀ i j, A i j = A j i}
      rw [e]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((continuous_apply j).comp (continuous_apply i))
          ((continuous_apply i).comp (continuous_apply j))
    · have e : {A : Mat n | directional r M R A} = ⋂ u : Vec n, ⋂ P : Mat n, ⋂ _ : P ∈ shapeBox M R,
          {A : Mat n | boxRadius r u + Real.sqrt (qform P u) ≤ Real.sqrt (qform A u)} := by
        ext A; simp [directional]
      show IsClosed {A : Mat n | directional r M R A}
      rw [e]
      exact isClosed_iInter fun u => isClosed_iInter fun P => isClosed_iInter fun _ =>
        isClosed_le continuous_const (Real.continuous_sqrt.comp (hqc u))
    · exact isClosed_le (Continuous.matrix_det continuous_id) continuous_const
  have hKsub : K ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-B) B := by
    intro A hA i _ j _
    exact hB A hA.1 hA.2.1 hA.2.2 i j
  have hKcpt : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKc hKsub
  have hCK : C ∈ K := by
    refine ⟨fun i j => ?_, hCdir, le_rfl⟩
    have := hCpd.isHermitian.apply j i
    simpa using this
  obtain ⟨Q, hQK, hQmin⟩ := hKcpt.exists_isMinOn ⟨C, hCK⟩
    (Continuous.matrix_det continuous_id).continuousOn
  have hQpd : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simpa using hQK.1 j i
    · have h0 : 0 < qform P0 u := by
        have := hP0.1.dotProduct_mulVec_pos hu
        simpa [qform] using this
      have := qform_ge r M R hr Q P0 hP0 hQK.2.1 u
      simp only [star_trivial]
      change 0 < qform Q u
      linarith
  refine ⟨Q, hQpd, hQK.2.1, fun A hA hAdir => ?_⟩
  by_cases hle : A.det ≤ C.det
  · have hAK : A ∈ K := by
      refine ⟨fun i j => ?_, hAdir, hle⟩
      have := hA.isHermitian.apply j i
      simpa using this
    exact hQmin hAK
  · have := hQmin hCK
    have h' : Q.det ≤ C.det := this
    push_neg at hle
    linarith

lemma optimal_iff (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i)
    (hne : (shapeBox M R).Nonempty) (c : Vec n) (Q : Mat n) :
    optimal o r M R c Q ↔
      c = o ∧ Q.PosDef ∧ directional r M R Q ∧
      ∀ A : Mat n, A.PosDef → directional r M R A → Q.det ≤ A.det := by
  constructor
  · rintro ⟨hQ, henc, hmin⟩
    have hco : c = o := by
      by_contra hc
      obtain ⟨Q', hQ', henc', hlt⟩ := shrink o r M R hr hne c Q hQ henc hc
      have := hmin o Q' hQ' henc'
      linarith
    subst hco
    refine ⟨rfl, hQ, (directional_iff c r M R hr Q hQ).mp henc, fun A hA hdir => ?_⟩
    exact hmin c A hA ((directional_iff c r M R hr A hA).mpr hdir)
  · rintro ⟨rfl, hQ, hdir, hmin⟩
    refine ⟨hQ, (directional_iff c r M R hr Q hQ).mpr hdir, fun b L hL henc => ?_⟩
    exact hmin L hL ((directional_iff c r M R hr L hL).mp (encloses_center c r M R hr b L hL henc))

end OMA.P_mo_182758

open OMA.P_mo_182758 in
theorem OMA.solution : type_of% @OMA.S_mo_182758.main := by
  intro n o r M R hr hR hM hsym hne
  refine ⟨?_, optimal_iff o r M R hr hne, fun hS c Q hQ => vertex o r M R hr hR hM hsym hS c Q hQ,
    fun β hβ => cheap o r M R hr hR hM hsym hne β hβ⟩
  obtain ⟨Q, hQ, hdir, hmin⟩ := exists_min o r M R hr hR hM hsym hne
  exact ⟨Q, (optimal_iff o r M R hr hne o Q).mpr ⟨rfl, hQ, hdir, hmin⟩⟩
