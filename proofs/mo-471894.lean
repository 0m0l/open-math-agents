import OMAStatements.S_mo_471894
import Mathlib.Tactic

namespace OMA.S_mo_471894.Sol

def val (a : Q) : ℚ := (a.num : ℚ) / a.den

lemma denom (a : Q) : (0 : ℚ) < a.den := by
  exact_mod_cast a.den_pos

lemma ofInt (n : Int) : val (qOfInt n) = n := by
  simp [val, qOfInt]

lemma ofPair (n d : Nat) (hd : d > 0) :
    val (qOfNatPair n d hd) = (n : ℚ) / d := by
  simp [val, qOfNatPair]

lemma add (a b : Q) : val (qAdd a b) = val a + val b := by
  simp only [val, qAdd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [div_add_div _ _ (denom a).ne' (denom b).ne']
  <;> ring

lemma neg (a : Q) : val (qNeg a) = -val a := by
  simp [val, qNeg, neg_div]

lemma sub (a b : Q) : val (qSub a b) = val a - val b := by
  rw [qSub, add, neg, sub_eq_add_neg]

lemma mul (a b : Q) : val (qMul a b) = val a * val b := by
  simp only [val, qMul, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

lemma eqv (a b : Q) : qEq a b ↔ val a = val b := by
  rw [qEq, val, val, div_eq_div_iff (denom a).ne' (denom b).ne']
  norm_cast

lemma le (a b : Q) : qLe a b ↔ val a ≤ val b := by
  rw [qLe, val, val, div_le_div_iff₀ (denom a) (denom b)]
  norm_cast

lemma lt (a b : Q) : qLt a b ↔ val a < val b := by
  rw [qLt, val, val, div_lt_div_iff₀ (denom a) (denom b)]
  norm_cast

lemma dist (p q : QPt) :
    val (dist2 p q) = (val p.1 - val q.1)^2 + (val p.2 - val q.2)^2 := by
  simp only [dist2, add, mul, sub, sq]

lemma mix {a b c d t : ℚ} (h : a ≤ b) (g : c ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * a + t * c ≤ (1 - t) * b + t * d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left g ht)

lemma cut (S : QPt → Prop) (u v c : Q) (hS : IsConvex S) :
    IsConvex (fun p => S p ∧ qLe (qAdd (qMul u p.1) (qMul v p.2)) c) := by
  intro p q hp hq t ht ht'
  refine ⟨hS p q hp.1 hq.1 t ht ht', ?_⟩
  have h := hp.2
  have g := hq.2
  simp only [le, add, mul, sub, ofInt, Int.cast_zero, Int.cast_one] at h g ht ht' ⊢
  linarith only [mix h g ht ht']

lemma boxConvex (l r s u : Q) :
    IsConvex (fun p => qLe l p.1 ∧ qLe p.1 r ∧ qLe s p.2 ∧ qLe p.2 u) := by
  intro p q hp hq t ht ht'
  simp only [le, add, mul, sub, ofInt, Int.cast_zero, Int.cast_one] at hp hq ht ht' ⊢
  exact ⟨by linarith only [mix hp.1 hq.1 ht ht'],
    by linarith only [mix hp.2.1 hq.2.1 ht ht'],
    by linarith only [mix hp.2.2.1 hq.2.2.1 ht ht'],
    by linarith only [mix hp.2.2.2 hq.2.2.2 ht ht']⟩

lemma boxCongr (l r s u L R S U : Q)
    (hx : val R - val L = val r - val l) (hy : val U - val S = val u - val s) :
    IsCongruent (fun p => qLe l p.1 ∧ qLe p.1 r ∧ qLe s p.2 ∧ qLe p.2 u)
      (fun p => qLe L p.1 ∧ qLe p.1 R ∧ qLe S p.2 ∧ qLe p.2 U) := by
  let dx := qSub L l
  let dy := qSub S s
  refine ⟨fun p => (qAdd p.1 dx, qAdd p.2 dy), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p q
    erw [eqv, dist, dist]
    simp only [add]
    ring
  · intro y
    refine ⟨(qSub y.1 dx, qSub y.2 dy), ?_⟩
    simp [eqv, add, sub]
  · intro p hp
    simp only [le, add, dx, dy, sub] at hp ⊢
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro q hq
    refine ⟨(qSub q.1 dx, qSub q.2 dy), ?_, ?_⟩
    · simp only [le, sub, dx, dy] at hq ⊢
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hq
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp [eqv, add, sub]

lemma vert (a b : Q) (m j : Nat) (hm : m > 0) :
    IsCongruent (vertStrip a b m 0 hm) (vertStrip a b m j hm) := by
  unfold vertStrip
  apply boxCongr
  · simp only [mul, ofPair, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  · rfl

lemma horiz (a b : Q) (m j : Nat) (hm : m > 0) :
    IsCongruent (horizStrip a b m 0 hm) (horizStrip a b m j hm) := by
  unfold horizStrip
  apply boxCongr
  · rfl
  · simp only [mul, ofPair, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring

lemma separate {A B : QPt → Prop} (p q : QPt) (hp : A p) (hq : A q)
    (d : ℚ) (bound : ∀ x y, B x → B y → val (dist2 x y) ≤ d)
    (gap : d < val (dist2 p q)) : ¬ IsCongruent A B := by
  rintro ⟨T, hT, hmap, _⟩
  have h := bound (T p) (T q) (hmap p hp) (hmap q hq)
  rw [(eqv _ _).mp (hT.1 p q)] at h
  exact gap.not_ge h

lemma strips (a b : Q) (m : Nat) (hm : m ≥ 2)
    (ha : qLt (qOfInt 0) a) (hab : qLt a b) :
    ¬ IsCongruent (vertStrip a b m 0 (by omega)) (horizStrip a b m 0 (by omega)) := by
  simp only [lt, ofInt, Int.cast_zero] at ha hab
  have hb := ha.trans hab
  have hm' : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0 : ℚ) < m := lt_trans zero_lt_one hm'
  have hr : 0 < (1 : ℚ) / m := one_div_pos.mpr hm0
  have hr' : (1 : ℚ) / m < 1 := (div_lt_one hm0).mpr hm'
  refine separate (qOfInt 0, qOfInt 0) (qMul (qOfNatPair 1 m (by omega)) a, b)
    ?_ ?_ (val a ^ 2 + (1 / (m : ℚ) * val b)^2) ?_ ?_
  · simpa [vertStrip, le, mul, ofPair, ofInt, hb.le] using (mul_pos hr ha).le
  · simpa [vertStrip, le, mul, ofPair, ofInt, hb.le] using (mul_pos hr ha).le
  · intro x y hx hy
    simp only [horizStrip, le, mul, ofPair, ofInt, Int.cast_zero, Nat.cast_zero,
      Nat.cast_one, zero_div, zero_mul, zero_add] at hx hy
    obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃, hy₄⟩ := hy
    rw [dist]
    exact add_le_add (sq_le_sq' (by linarith) (by linarith))
      (sq_le_sq' (by linarith) (by linarith))
  · erw [dist]
    simp only [ofInt, Int.cast_zero, mul, ofPair, Nat.cast_one, zero_sub, neg_sq]
    have h₁ := sq_lt_sq' (by linarith : -val b < val a) hab
    have h₂ : ((1 : ℚ) / m)^2 < 1 := by
      simpa using sq_lt_sq' (by linarith : -(1 : ℚ) < 1 / (m : ℚ)) hr'
    linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

lemma square : IsConvex unitSquare :=
  boxConvex (qOfInt (-1)) (qOfInt 1) (qOfInt (-1)) (qOfInt 1)

lemma halves (k : Nat) (_hk : k ≥ 1) :
    IsConvex (halfPos k) ∧ IsConvex (halfNeg k) ∧ IsCongruent (halfPos k) (halfNeg k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq t ht ht'
    refine ⟨square p q hp.1 hq.1 t ht ht', ?_⟩
    have h := hp.2
    have g := hq.2
    simp only [le, add, mul, sub, ofInt, Int.cast_zero, Int.cast_one] at h g ht ht' ⊢
    linarith only [mix h g ht ht']
  · intro p q hp hq t ht ht'
    refine ⟨square p q hp.1 hq.1 t ht ht', ?_⟩
    have h := hp.2
    have g := hq.2
    simp only [le, add, mul, sub, ofInt, Int.cast_zero, Int.cast_one] at h g ht ht' ⊢
    linarith only [mix h g ht ht']
  · refine ⟨fun p => (qNeg p.1, qNeg p.2), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p q
      erw [eqv, dist, dist]
      simp only [neg]
      ring
    · intro y
      exact ⟨(qNeg y.1, qNeg y.2), by simp [eqv, neg]⟩
    · intro p hp
      simp only [halfPos, halfNeg, unitSquare, le, neg, add, mul, ofInt,
        Int.cast_neg, Int.cast_one, Int.cast_zero] at hp ⊢
      obtain ⟨⟨a, b, c, d⟩, e⟩ := hp
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    · intro q hq
      refine ⟨(qNeg q.1, qNeg q.2), ?_, by simp [eqv, neg]⟩
      simp only [halfPos, halfNeg, unitSquare, le, neg, add, mul, ofInt,
        Int.cast_neg, Int.cast_one, Int.cast_zero] at hq ⊢
      obtain ⟨⟨a, b, c, d⟩, e⟩ := hq
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩

lemma diam (k : Nat) (hk : 1 ≤ k) (p q : QPt)
    (hp : halfPos k p) (hq : halfPos k q) :
    val (dist2 p q) ≤ 4 + (1 + 1 / (k : ℚ))^2 := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  simp only [halfPos, unitSquare, le, ofInt, add, mul, Int.cast_neg, Int.cast_zero,
    Int.cast_one, Int.cast_natCast] at hp hq
  obtain ⟨⟨a, b, _, d⟩, e⟩ := hp
  obtain ⟨⟨f, g, _, i⟩, j⟩ := hq
  have h : (-1 : ℚ) / k ≤ val p.2 := (div_le_iff₀ hk0).mpr (by linarith)
  have h' : (-1 : ℚ) / k ≤ val q.2 := (div_le_iff₀ hk0).mpr (by linarith)
  rw [neg_div] at h h'
  rw [dist, show (4 : ℚ) = 2^2 by norm_num]
  exact add_le_add (sq_le_sq' (by linarith) (by linarith))
    (sq_le_sq' (by linarith) (by linarith))

lemma distinct (k n : Nat) (hk : 1 ≤ k) (hkn : k < n) :
    ¬ IsCongruent (halfPos k) (halfPos n) := by
  have h₁ : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have h₂ : (k : ℚ) < n := by exact_mod_cast hkn
  have hk0 := lt_of_lt_of_le zero_lt_one h₁
  have hn0 := hk0.trans h₂
  refine separate (qOfInt (-1), qOfInt 1)
    (qOfInt 1, qNeg (qOfNatPair 1 k (by omega))) ?_ ?_ _
    (diam n (by omega)) ?_
  · norm_num [halfPos, unitSquare, le, ofInt, add, mul]
    <;> linarith
  · have h := (div_le_one hk0).mpr h₁
    have h' := one_div_pos.mpr hk0
    have he : (k : ℚ) * -(1 / (k : ℚ)) = -1 := by field_simp
    simp only [halfPos, unitSquare, le, ofInt, add, mul, neg, ofPair,
      Int.cast_neg, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  · erw [dist]
    simp only [ofInt, neg, ofPair, Int.cast_neg, Int.cast_one, Nat.cast_one,
      sub_neg_eq_add]
    have h := one_div_lt_one_div_of_lt hk0 h₂
    have hsq : (1 + 1 / (n : ℚ))^2 < (1 + 1 / (k : ℚ))^2 :=
      sq_lt_sq' (by linarith [one_div_pos.mpr hn0]) (by linarith)
    linarith only [hsq]

end OMA.S_mo_471894.Sol

open OMA.S_mo_471894.Sol

theorem OMA.solution : type_of% @OMA.S_mo_471894.main := by
  refine ⟨cut, ?_, halves, distinct⟩
  intro a b m hm ha hab
  refine ⟨boxConvex _ _ _ _, ?_, ?_, strips a b m hm ha hab⟩
  · intro j _
    exact ⟨boxConvex _ _ _ _, vert a b m j (by omega)⟩
  · intro j _
    exact ⟨boxConvex _ _ _ _, horiz a b m j (by omega)⟩
