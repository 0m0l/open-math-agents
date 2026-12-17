import OMAStatements.S_arxiv_2412_15179

namespace Arxiv241215179Proof

open MeasureTheory Set Filter

/-! ### Part 1: Algebraic maximizer and cubic arithmetic mod `p^4 - 4p^3 - 3p^2 - 2p + 2` -/

private noncomputable def objFun (p : ℝ) : ℝ :=
  p * (2 - p) / (1 + p + p ^ 2 + p ^ 3)

private def minPoly (p : ℝ) : ℝ :=
  p ^ 4 - 4 * p ^ 3 - 3 * p ^ 2 - 2 * p + 2

private lemma exists_pStar :
    ∃ p : ℝ, (474 : ℝ) / 1000 ≤ p ∧ p ≤ (475 : ℝ) / 1000 ∧ minPoly p = 0 := by
  have hcont : ContinuousOn minPoly (Icc ((474 : ℝ) / 1000) ((475 : ℝ) / 1000)) := by
    unfold minPoly
    fun_prop
  have h1 : minPoly ((474 : ℝ) / 1000) > 0 := by
    unfold minPoly; norm_num
  have h2 : minPoly ((475 : ℝ) / 1000) < 0 := by
    unfold minPoly; norm_num
  have h0 : (0 : ℝ) ∈ Icc (minPoly ((475 : ℝ) / 1000)) (minPoly ((474 : ℝ) / 1000)) :=
    ⟨le_of_lt h2, le_of_lt h1⟩
  have hmem := intermediate_value_Icc' (by norm_num : (474 : ℝ) / 1000 ≤ (475 : ℝ) / 1000) hcont h0
  rcases hmem with ⟨p, ⟨hpL, hpU⟩, hp0⟩
  exact ⟨p, hpL, hpU, hp0⟩

private abbrev Poly4 := ℤ × ℤ × ℤ × ℤ

private def evalP (p : ℝ) (v : Poly4) : ℝ :=
  (v.1 : ℝ) + (v.2.1 : ℝ) * p + (v.2.2.1 : ℝ) * p ^ 2 + (v.2.2.2 : ℝ) * p ^ 3

private def add4 (a b : Poly4) : Poly4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def sub4 (a b : Poly4) : Poly4 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

private def smul4 (k : ℤ) (a : Poly4) : Poly4 :=
  (k * a.1, k * a.2.1, k * a.2.2.1, k * a.2.2.2)

private def mul4 (a b : Poly4) : Poly4 :=
  let r0 := a.1 * b.1
  let r1 := a.1 * b.2.1 + a.2.1 * b.1
  let r2 := a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1
  let r3 := a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1
  let r4 := a.2.1 * b.2.2.2 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.1
  let r5 := a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1
  let r6 := a.2.2.2 * b.2.2.2
  let r5' := r5 + 4 * r6
  let r4' := r4 + 3 * r6
  let r3' := r3 + 2 * r6
  let r2' := r2 - 2 * r6
  let r4'' := r4' + 4 * r5'
  let r3'' := r3' + 3 * r5'
  let r2'' := r2' + 2 * r5'
  let r1' := r1 - 2 * r5'
  (r0 - 2 * r4'', r1' + 2 * r4'', r2'' + 3 * r4'', r3'' + 4 * r4'')

private lemma evalP_add4 (p : ℝ) (a b : Poly4) :
    evalP p (add4 a b) = evalP p a + evalP p b := by
  simp only [evalP, add4, Int.cast_add]; ring

private lemma evalP_sub4 (p : ℝ) (a b : Poly4) :
    evalP p (sub4 a b) = evalP p a - evalP p b := by
  simp only [evalP, sub4, Int.cast_sub]; ring

private lemma evalP_smul4 (p : ℝ) (k : ℤ) (a : Poly4) :
    evalP p (smul4 k a) = (k : ℝ) * evalP p a := by
  simp only [evalP, smul4, Int.cast_mul]; ring

private lemma evalP_mul4 (p : ℝ) (hp : minPoly p = 0) (a b : Poly4) :
    evalP p (mul4 a b) = evalP p a * evalP p b := by
  unfold minPoly at hp
  simp only [evalP, mul4, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -((a.2.2.2 : ℝ) * (b.2.2.2 : ℝ) * p ^ 2 +
      ((a.2.2.1 : ℝ) * (b.2.2.2 : ℝ) + (a.2.2.2 : ℝ) * (b.2.2.1 : ℝ) +
        4 * ((a.2.2.2 : ℝ) * (b.2.2.2 : ℝ))) * p +
      ((a.2.1 : ℝ) * (b.2.2.2 : ℝ) + (a.2.2.1 : ℝ) * (b.2.2.1 : ℝ) +
        (a.2.2.2 : ℝ) * (b.2.1 : ℝ) + 3 * ((a.2.2.2 : ℝ) * (b.2.2.2 : ℝ)) +
        4 * ((a.2.2.1 : ℝ) * (b.2.2.2 : ℝ) + (a.2.2.2 : ℝ) * (b.2.2.1 : ℝ) +
          4 * ((a.2.2.2 : ℝ) * (b.2.2.2 : ℝ))))) * hp

private def polyC4 : Poly4 := (0, 6, -6, 1)
private def polyE2 : Poly4 := (-1, 6, -6, 1)
private def polyMQP4 : Poly4 := (0, -6, -8, 2)
private def polyMPQ6 : Poly4 := (-2, -6, -3, 1)

private lemma evalP_polyC4 (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p) (hp : minPoly p = 0) :
    evalP p polyC4 = 4 * objFun p := by
  have hden : (1 : ℝ) + p + p ^ 2 + p ^ 3 ≠ 0 := by nlinarith
  unfold objFun evalP polyC4
  unfold minPoly at hp
  field_simp [hden]
  norm_num
  linear_combination (p ^ 2 - p) * hp

private lemma evalP_polyE2 (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p) (hp : minPoly p = 0) :
    evalP p polyE2 = 2 * (2 * objFun p - 1 / 2) := by
  have hC := evalP_polyC4 p hpL hp
  unfold evalP polyC4 at hC
  unfold evalP polyE2
  norm_num at hC ⊢
  linarith

private lemma objFun_pos (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p) (hpU : p ≤ (475 : ℝ) / 1000) :
    0 < objFun p := by
  unfold objFun
  apply div_pos <;> nlinarith

private lemma two_objFun_sub_half_pos (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p)
    (hpU : p ≤ (475 : ℝ) / 1000) (hp : minPoly p = 0) :
    0 < 2 * objFun p - 1 / 2 := by
  have hE := evalP_polyE2 p hpL hp
  have hval : 0 < evalP p polyE2 := by
    unfold evalP polyE2
    norm_num
    nlinarith [sq_nonneg (p - 474 / 1000)]
  linarith

private def lbInt (v : Poly4) : ℤ :=
  1000000000 * v.1 +
    (if 0 ≤ v.2.1 then 474 else 475) * 1000000 * v.2.1 +
    (if 0 ≤ v.2.2.1 then 224676 else 225625) * 1000 * v.2.2.1 +
    (if 0 ≤ v.2.2.2 then 106496424 else 107171875) * v.2.2.2

private lemma evalP_nonneg_of_lbInt {p : ℝ} (hpL : (474 : ℝ) / 1000 ≤ p)
    (hpU : p ≤ (475 : ℝ) / 1000) {v : Poly4} (hlb : 0 ≤ lbInt v) :
    0 ≤ evalP p v := by
  have h1 : (if 0 ≤ v.2.1 then (474 : ℝ) else 475) * 1000000 * (v.2.1 : ℝ) ≤
      1000000000 * ((v.2.1 : ℝ) * p) := by
    split_ifs with h
    · have hv : (0 : ℝ) ≤ (v.2.1 : ℝ) := by exact_mod_cast h
      nlinarith
    · have hv : (v.2.1 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      nlinarith
  have hp2L : (224676 : ℝ) / 1000000 ≤ p ^ 2 := by nlinarith
  have hp2U : p ^ 2 ≤ (225625 : ℝ) / 1000000 := by nlinarith
  have h2 : (if 0 ≤ v.2.2.1 then (224676 : ℝ) else 225625) * 1000 * (v.2.2.1 : ℝ) ≤
      1000000000 * ((v.2.2.1 : ℝ) * p ^ 2) := by
    split_ifs with h
    · have hv : (0 : ℝ) ≤ (v.2.2.1 : ℝ) := by exact_mod_cast h
      nlinarith
    · have hv : (v.2.2.1 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      nlinarith
  have hp3L : (106496424 : ℝ) / 1000000000 ≤ p ^ 3 := by nlinarith
  have hp3U : p ^ 3 ≤ (107171875 : ℝ) / 1000000000 := by nlinarith
  have h3 : (if 0 ≤ v.2.2.2 then (106496424 : ℝ) else 107171875) * (v.2.2.2 : ℝ) ≤
      1000000000 * ((v.2.2.2 : ℝ) * p ^ 3) := by
    split_ifs with h
    · have hv : (0 : ℝ) ≤ (v.2.2.2 : ℝ) := by exact_mod_cast h
      nlinarith
    · have hv : (v.2.2.2 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      nlinarith
  have hlbR : (0 : ℝ) ≤ (lbInt v : ℝ) := by exact_mod_cast hlb
  unfold lbInt at hlbR
  push_cast at hlbR
  unfold evalP
  linarith

/-! ### Part 2: Discrete 4-point flag algebra check (141 valid tuples out of 3072) -/

private structure TupleBits where
  c01 : Bool
  c02 : Bool
  c03 : Bool
  c12 : Bool
  c13 : Bool
  c23 : Bool
  t012 : Bool
  t013 : Bool
  t023 : Bool
  t123 : Bool
  deriving DecidableEq

private def getC (b : TupleBits) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 1 => b.c01
  | 0, 2 => b.c02
  | 0, 3 => b.c03
  | 1, 2 => b.c12
  | 1, 3 => b.c13
  | 2, 3 => b.c23
  | _, _ => false

private def getT (b : TupleBits) (i j k : Fin 4) : Bool :=
  match i.1, j.1, k.1 with
  | 0, 1, 2 => b.t012
  | 0, 1, 3 => b.t013
  | 0, 2, 3 => b.t023
  | 1, 2, 3 => b.t123
  | _, _, _ => false

private def validBits (b : TupleBits) (w : Fin 3) : Bool :=
  if (!b.c02) && (b.c01 || b.c12) then false
  else if (!b.c03) && (b.c01 || b.c13 || b.c02 || b.c23) then false
  else if (!b.c13) && (b.c12 || b.c23) then false
  else if b.t012 && b.c12 then false
  else if b.t013 && b.c13 then false
  else if b.t023 && b.c23 then false
  else if b.t123 && b.c23 then false
  else if b.t013 && (!b.t012) then false
  else if b.t123 && (!b.t023) then false
  else if w.1 == 2 && ((!b.c02) || (!b.t123) || (b.t012 && (!b.c01))) then false
  else if w.1 ≥ 1 && ((b.t013 && b.t123 && (!b.c02)) ||
                      (b.t012 && b.t123 && (!b.c03)) ||
                      (b.t013 && b.t023 && (!b.c03))) then false
  else true

private def w0Poly (b : TupleBits) (i j u : Fin 4) : Poly4 :=
  let (x, y, z) :=
    if u < i then (u, i, j)
    else if u < j then (i, u, j)
    else (i, j, u)
  if getT b x y z then
    if !(getC b x z) then (4, 0, 0, 0)
    else if u == x && getC b x y then polyMQP4
    else (2, 0, 0, 0)
  else
    if u == x && getC b x z then (-1, 0, 0, 0)
    else (0, 0, 0, 0)

private def w1Poly (b : TupleBits) (i j u : Fin 4) : Poly4 :=
  if u < j && (u < i || getC b u j) then (6, 0, 0, 0)
  else if i < u then
    let (mn, mx) := if u < j then (u, j) else (j, u)
    if !(getC b mn mx) && getT b i mn mx then
      if getC b i mn then polyMPQ6 else (-3, 0, 0, 0)
    else (0, 0, 0, 0)
  else (0, 0, 0, 0)

private def pairTerm0 (b : TupleBits) (i j u1 u2 : Fin 4) : Poly4 :=
  if !(getC b i j) then smul4 2 (mul4 (w0Poly b i j u1) (w0Poly b i j u2)) else (0, 0, 0, 0)

private def pairTerm1 (b : TupleBits) (i j u1 u2 : Fin 4) : Poly4 :=
  if getC b i j then smul4 2 (mul4 (w1Poly b i j u1) (w1Poly b i j u2)) else (0, 0, 0, 0)

private def q0Poly (b : TupleBits) : Poly4 :=
  add4 (add4 (add4 (pairTerm0 b 0 1 2 3) (pairTerm0 b 0 2 1 3))
             (add4 (pairTerm0 b 0 3 1 2) (pairTerm0 b 1 2 0 3)))
       (add4 (pairTerm0 b 1 3 0 2) (pairTerm0 b 2 3 0 1))

private def q1Poly (b : TupleBits) : Poly4 :=
  add4 (add4 (add4 (pairTerm1 b 0 1 2 3) (pairTerm1 b 0 2 1 3))
             (add4 (pairTerm1 b 0 3 1 2) (pairTerm1 b 1 2 0 3)))
       (add4 (pairTerm1 b 1 3 0 2) (pairTerm1 b 2 3 0 1))

private def slackPoly (b : TupleBits) (w : Fin 3) : Poly4 :=
  sub4
    (sub4
      (sub4 (smul4 1728 polyC4) (1728 * (w.1 : ℤ), 0, 0, 0))
      (smul4 9 (mul4 polyC4 (q0Poly b))))
    (smul4 8 (mul4 polyE2 (q1Poly b)))

private def checkAllBits : Bool :=
  let bs : List Bool := [false, true]
  bs.all fun c01 => bs.all fun c02 => bs.all fun c03 =>
  bs.all fun c12 => bs.all fun c13 => bs.all fun c23 =>
  bs.all fun t012 => bs.all fun t013 => bs.all fun t023 => bs.all fun t123 =>
    let b : TupleBits := ⟨c01, c02, c03, c12, c13, c23, t012, t013, t023, t123⟩
    ([0, 1, 2] : List (Fin 3)).all fun w =>
      !(validBits b w) || decide (0 ≤ lbInt (slackPoly b w))

private lemma checkAllBits_true : checkAllBits = true := by decide

private lemma mem_boolList (x : Bool) : x ∈ ([false, true] : List Bool) := by
  cases x <;> simp

private lemma mem_fin3List (w : Fin 3) : w ∈ ([0, 1, 2] : List (Fin 3)) := by
  fin_cases w <;> simp

private lemma lbInt_slackPoly_nonneg (b : TupleBits) (w : Fin 3) (hv : validBits b w = true) :
    0 ≤ lbInt (slackPoly b w) := by
  rcases b with ⟨c01, c02, c03, c12, c13, c23, t012, t013, t023, t123⟩
  have h := checkAllBits_true
  unfold checkAllBits at h
  have h1 := List.all_eq_true.mp h c01 (mem_boolList c01)
  have h2 := List.all_eq_true.mp h1 c02 (mem_boolList c02)
  have h3 := List.all_eq_true.mp h2 c03 (mem_boolList c03)
  have h4 := List.all_eq_true.mp h3 c12 (mem_boolList c12)
  have h5 := List.all_eq_true.mp h4 c13 (mem_boolList c13)
  have h6 := List.all_eq_true.mp h5 c23 (mem_boolList c23)
  have h7 := List.all_eq_true.mp h6 t012 (mem_boolList t012)
  have h8 := List.all_eq_true.mp h7 t013 (mem_boolList t013)
  have h9 := List.all_eq_true.mp h8 t023 (mem_boolList t023)
  have h10 := List.all_eq_true.mp h9 t123 (mem_boolList t123)
  have h11 := List.all_eq_true.mp h10 w (mem_fin3List w)
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h11
  exact h11

/-! ### Part 3: Measurable 3-variable flag functions and pointwise 4-tuple inequality -/

private noncomputable def F0 (p : ℝ) (x y u : ℝ) : ℝ :=
  if x < y ∧ y < 2 * x ∧ u ≠ x ∧ u ≠ y then
    if min (min x y) u + max (max x y) u <
        2 * (x + y + u - min (min x y) u - max (max x y) u) then
      if max (max x y) u < 2 * min (min x y) u then 1
      else if u < x ∧ 2 * u ≤ x then evalP p polyMQP4 / 4
      else 1 / 2
    else
      if u < x ∧ 2 * u ≤ y then -1 / 4
      else 0
  else 0

private noncomputable def F1 (p : ℝ) (x y u : ℝ) : ℝ :=
  if 2 * x ≤ y ∧ x < y ∧ u ≠ x ∧ u ≠ y then
    if u < y ∧ 2 * u ≤ y then 1
    else if x < u then
      if max u y < 2 * min u y ∧ x + max u y < 2 * min u y then
        if 2 * x ≤ min u y then evalP p polyMPQ6 / 6
        else -1 / 2
      else 0
    else 0
  else 0

private lemma measurable_F0 (p : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => F0 p q.1.1 q.1.2 q.2) := by
  unfold F0
  have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
  have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2) := measurable_snd
  have h2_1 : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) * q.1.1) := measurable_const.mul h1
  have h2_3 : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) * q.2) := measurable_const.mul h3
  have ha : Measurable (fun q : (ℝ × ℝ) × ℝ => min (min q.1.1 q.1.2) q.2) := (h1.min h2).min h3
  have hc : Measurable (fun q : (ℝ × ℝ) × ℝ => max (max q.1.1 q.1.2) q.2) := (h1.max h2).max h3
  have hb : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      q.1.1 + q.1.2 + q.2 - min (min q.1.1 q.1.2) q.2 - max (max q.1.1 q.1.2) q.2) :=
    (((h1.add h2).add h3).sub ha).sub hc
  have h2a : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) * min (min q.1.1 q.1.2) q.2) :=
    measurable_const.mul ha
  have h2b : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) *
      (q.1.1 + q.1.2 + q.2 - min (min q.1.1 q.1.2) q.2 - max (max q.1.1 q.1.2) q.2)) :=
    measurable_const.mul hb
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt h1 h2).inter ((measurableSet_lt h2 h2_1).inter
      ((measurableSet_eq_fun h3 h1).compl.inter (measurableSet_eq_fun h3 h2).compl))
  · refine Measurable.ite (measurableSet_lt (ha.add hc) h2b) ?_ ?_
    · refine Measurable.ite (measurableSet_lt hc h2a) measurable_const ?_
      exact Measurable.ite ((measurableSet_lt h3 h1).inter (measurableSet_le h2_3 h1))
        measurable_const measurable_const
    · exact Measurable.ite ((measurableSet_lt h3 h1).inter (measurableSet_le h2_3 h2))
        measurable_const measurable_const

private lemma measurable_F1 (p : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => F1 p q.1.1 q.1.2 q.2) := by
  unfold F1
  have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
  have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2) := measurable_snd
  have h2_1 : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) * q.1.1) := measurable_const.mul h1
  have h2_3 : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) * q.2) := measurable_const.mul h3
  have hmn : Measurable (fun q : (ℝ × ℝ) × ℝ => min q.2 q.1.2) := h3.min h2
  have hmx : Measurable (fun q : (ℝ × ℝ) × ℝ => max q.2 q.1.2) := h3.max h2
  have h2mn : Measurable (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) * min q.2 q.1.2) :=
    measurable_const.mul hmn
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le h2_1 h2).inter ((measurableSet_lt h1 h2).inter
      ((measurableSet_eq_fun h3 h1).compl.inter (measurableSet_eq_fun h3 h2).compl))
  · refine Measurable.ite ((measurableSet_lt h3 h2).inter (measurableSet_le h2_3 h2))
      measurable_const ?_
    refine Measurable.ite (measurableSet_lt h1 h3) ?_ measurable_const
    refine Measurable.ite ((measurableSet_lt hmx h2mn).inter
      (measurableSet_lt (h1.add hmx) h2mn)) ?_ measurable_const
    exact Measurable.ite (measurableSet_le h2_1 hmn) measurable_const measurable_const

private lemma F0_bdd (p : ℝ) : ∃ M : ℝ, ∀ x y u, |F0 p x y u| ≤ M := by
  refine ⟨max 1 |evalP p polyMQP4 / 4|, fun x y u => ?_⟩
  unfold F0
  split_ifs
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_max_right _ _
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_left _ _)

private lemma F1_bdd (p : ℝ) : ∃ M : ℝ, ∀ x y u, |F1 p x y u| ≤ M := by
  refine ⟨max 1 |evalP p polyMPQ6 / 6|, fun x y u => ?_⟩
  unfold F1
  split_ifs
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_max_right _ _
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_left _ _)

private noncomputable def tupleBitsOf (z : Fin 4 → ℝ) : TupleBits :=
  { c01 := decide (2 * z 0 ≤ z 1)
    c02 := decide (2 * z 0 ≤ z 2)
    c03 := decide (2 * z 0 ≤ z 3)
    c12 := decide (2 * z 1 ≤ z 2)
    c13 := decide (2 * z 1 ≤ z 3)
    c23 := decide (2 * z 2 ≤ z 3)
    t012 := decide (z 0 + z 2 < 2 * z 1)
    t013 := decide (z 0 + z 3 < 2 * z 1)
    t023 := decide (z 0 + z 3 < 2 * z 2)
    t123 := decide (z 1 + z 3 < 2 * z 2) }

private noncomputable def wOf (z : Fin 4 → ℝ) : Fin 3 :=
  if z 0 + z 1 + z 3 < 2 * z 2 then 2
  else if z 0 + z 1 + z 2 < 2 * z 3 then 1
  else 0

private lemma validBits_tupleBitsOf (z : Fin 4 → ℝ)
    (hpos : 0 < z 0) (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3) :
    validBits (tupleBitsOf z) (wOf z) = true := by
  set b := tupleBitsOf z
  set w := wOf z
  have h1 : ((!b.c02) && (b.c01 || b.c12)) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    rcases h with ⟨h02, h01' | h12'⟩ <;> linarith
  have h2 : ((!b.c03) && (b.c01 || b.c13 || b.c02 || b.c23)) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    rcases h with ⟨h03, ((h01' | h13') | h02') | h23'⟩ <;> linarith
  have h3 : ((!b.c13) && (b.c12 || b.c23)) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    rcases h with ⟨h13, h12' | h23'⟩ <;> linarith
  have h4 : (b.t012 && b.c12) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, decide_eq_true_eq] at h; linarith
  have h5 : (b.t013 && b.c13) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, decide_eq_true_eq] at h; linarith
  have h6 : (b.t023 && b.c23) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, decide_eq_true_eq] at h; linarith
  have h7 : (b.t123 && b.c23) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, decide_eq_true_eq] at h; linarith
  have h8 : (b.t013 && (!b.t012)) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h; linarith
  have h9 : (b.t123 && (!b.t023)) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h; linarith
  have hw2_imp : w.1 = 2 → z 0 + z 1 + z 3 < 2 * z 2 := by
    intro hw2; dsimp only [w, wOf] at hw2; split_ifs at hw2 with hc1 hc2
    · exact hc1
    · simp at hw2
    · simp at hw2
  have hw1_imp : 1 ≤ w.1 → z 0 + z 1 + z 2 < 2 * z 3 := by
    intro hw1; dsimp only [w, wOf] at hw1; split_ifs at hw1 with hc1 hc2
    · linarith
    · exact hc2
    · simp at hw1
  have h10 : (w.1 == 2 && ((!b.c02) || (!b.t123) || (b.t012 && (!b.c01)))) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨hw2, (hc02 | ht123) | ⟨ht012, hc01⟩⟩
    · have := hw2_imp hw2; linarith
    · have := hw2_imp hw2; linarith
    · have := hw2_imp hw2; linarith
  have h11 : (decide (w.1 ≥ 1) && ((b.t013 && b.t123 && (!b.c02)) ||
      (b.t012 && b.t123 && (!b.c03)) || (b.t013 && b.t023 && (!b.c03)))) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [b, tupleBitsOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨hw1, (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩⟩
    · have := hw1_imp hw1; linarith
    · have := hw1_imp hw1; linarith
    · have := hw1_imp hw1; linarith
  unfold validBits
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Bool.false_eq_true, ↓reduceIte]

private lemma getC_eq (z : Fin 4 → ℝ) {i j : Fin 4} (hij : i < j) :
    getC (tupleBitsOf z) i j = decide (2 * z i ≤ z j) := by
  fin_cases i <;> fin_cases j <;> simp_all [getC, tupleBitsOf]

private lemma getT_eq (z : Fin 4 → ℝ) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    getT (tupleBitsOf z) i j k = decide (z i + z k < 2 * z j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [getT, tupleBitsOf]

private lemma F0_eq_evalP (p : ℝ) (z : Fin 4 → ℝ) (hmono : StrictMono z)
    {i j u : Fin 4} (hij : i < j) (hui : u ≠ i) (huj : u ≠ j)
    (hclose : z j < 2 * z i) :
    F0 p (z i) (z j) (z u) = evalP p (w0Poly (tupleBitsOf z) i j u) / 4 := by
  have h1 : z i < z j := hmono hij
  have hne1 : z u ≠ z i := fun h => hui (hmono.injective h)
  have hne2 : z u ≠ z j := fun h => huj (hmono.injective h)
  unfold F0 w0Poly
  rw [if_pos ⟨h1, hclose, hne1, hne2⟩]
  by_cases hu1 : u < i
  · have hu2 : u < j := lt_trans hu1 hij
    have hzu1 : z u < z i := hmono hu1
    have hzu2 : z u < z j := hmono hu2
    have hmin : min (min (z i) (z j)) (z u) = z u := by rw [min_eq_left h1.le, min_eq_right hzu1.le]
    have hmax : max (max (z i) (z j)) (z u) = z j := by rw [max_eq_right h1.le, max_eq_left hzu2.le]
    have hmid : z i + z j + z u - z u - z j = z i := by ring
    simp only [hu1, ↓reduceIte, hmin, hmax, hmid, hzu1, true_and, beq_self_eq_true,
      getT_eq z hu1 hij, getC_eq z hu2, getC_eq z hu1]
    by_cases ht : z u + z j < 2 * z i
    · simp only [ht, decide_true, ↓reduceIte]
      by_cases hcz : 2 * z u ≤ z j
      · have hnc : ¬ (z j < 2 * z u) := not_lt.mpr hcz
        simp only [hcz, hnc, decide_true, Bool.not_true, ↓reduceIte]
        by_cases hcy : 2 * z u ≤ z i
        · simp [hcy]
        · simp [hcy, evalP]; norm_num
      · have hc : z j < 2 * z u := lt_of_not_ge hcz
        simp [hcz, hc, evalP]
    · simp only [ht, decide_false, ↓reduceIte]
      by_cases hcz : 2 * z u ≤ z j
      · simp [hcz, evalP]
      · simp [hcz, evalP]
  · have hiu : i < u := lt_of_le_of_ne (le_of_not_gt hu1) hui.symm
    have hziu : z i < z u := hmono hiu
    have hnzu1 : ¬ (z u < z i) := not_lt.mpr hziu.le
    by_cases hu2 : u < j
    · have hzuj : z u < z j := hmono hu2
      have hmin : min (min (z i) (z j)) (z u) = z i := by rw [min_eq_left h1.le, min_eq_left hziu.le]
      have hmax : max (max (z i) (z j)) (z u) = z j := by rw [max_eq_right h1.le, max_eq_left hzuj.le]
      have hmid : z i + z j + z u - z i - z j = z u := by ring
      have hne_ui : (u == i) = false := beq_false_of_ne hui
      have hcl : decide (2 * z i ≤ z j) = false := decide_eq_false (not_le.mpr hclose)
      simp only [hu1, hu2, ↓reduceIte, hmin, hmax, hmid, hnzu1, false_and, hne_ui,
        getT_eq z hiu hu2, getC_eq z hij, hcl, Bool.not_false, Bool.false_and, hclose]
      by_cases ht : z i + z j < 2 * z u
      · simp [ht, evalP]
      · simp [ht, evalP]
    · have hju : j < u := lt_of_le_of_ne (le_of_not_gt hu2) huj.symm
      have hzju : z j < z u := hmono hju
      have hmin : min (min (z i) (z j)) (z u) = z i := by rw [min_eq_left h1.le, min_eq_left hziu.le]
      have hmax : max (max (z i) (z j)) (z u) = z u := by rw [max_eq_right h1.le, max_eq_right hzju.le]
      have hmid : z i + z j + z u - z i - z u = z j := by ring
      have hne_ui : (u == i) = false := beq_false_of_ne hui
      simp only [hu1, hu2, ↓reduceIte, hmin, hmax, hmid, hnzu1, false_and, hne_ui,
        getT_eq z hij hju, getC_eq z hiu, Bool.false_and]
      by_cases ht : z i + z u < 2 * z j
      · simp only [ht, decide_true, ↓reduceIte]
        by_cases hcz : 2 * z i ≤ z u
        · have hnc : ¬ (z u < 2 * z i) := not_lt.mpr hcz
          simp [hcz, hnc, evalP]; norm_num
        · have hc : z u < 2 * z i := lt_of_not_ge hcz
          simp [hcz, hc, evalP]
      · simp [ht, evalP]

private lemma F1_eq_evalP (p : ℝ) (z : Fin 4 → ℝ) (hmono : StrictMono z)
    {i j u : Fin 4} (hij : i < j) (hui : u ≠ i) (huj : u ≠ j)
    (hfar : 2 * z i ≤ z j) :
    F1 p (z i) (z j) (z u) = evalP p (w1Poly (tupleBitsOf z) i j u) / 6 := by
  have h1 : z i < z j := hmono hij
  have hne1 : z u ≠ z i := fun h => hui (hmono.injective h)
  have hne2 : z u ≠ z j := fun h => huj (hmono.injective h)
  unfold F1 w1Poly
  rw [if_pos ⟨hfar, h1, hne1, hne2⟩]
  by_cases hu1 : u < i
  · have hu2 : u < j := lt_trans hu1 hij
    have hzu1 : z u < z i := hmono hu1
    have hzu2 : z u < z j := hmono hu2
    have h2uj : 2 * z u ≤ z j := by linarith
    simp only [hu1, hu2, hzu2, h2uj, true_and, ↓reduceIte, evalP]
    norm_num
  · have hiu : i < u := lt_of_le_of_ne (le_of_not_gt hu1) hui.symm
    have hziu : z i < z u := hmono hiu
    by_cases hu2 : u < j
    · have hzuj : z u < z j := hmono hu2
      have hmin : min (z u) (z j) = z u := min_eq_left hzuj.le
      have hmax : max (z u) (z j) = z j := max_eq_right hzuj.le
      simp only [hu1, hu2, hiu, hzuj, hziu, hmin, hmax, true_and, ↓reduceIte,
        getC_eq z hu2, getC_eq z hiu, getT_eq z hiu hu2]
      by_cases h2uj : 2 * z u ≤ z j
      · simp [h2uj, evalP]
      · have hlt_uj : z j < 2 * z u := lt_of_not_ge h2uj
        simp only [h2uj, hlt_uj, decide_false, Bool.not_false, true_and, Bool.true_and, ↓reduceIte]
        by_cases ht : z i + z j < 2 * z u
        · simp only [ht, decide_true, ↓reduceIte]
          by_cases h2iu : 2 * z i ≤ z u
          · simp [h2iu]
          · simp [h2iu, evalP]; norm_num
        · simp [ht, evalP]
    · have hju : j < u := lt_of_le_of_ne (le_of_not_gt hu2) huj.symm
      have hzju : z j < z u := hmono hju
      have hmin : min (z u) (z j) = z j := min_eq_right hzju.le
      have hmax : max (z u) (z j) = z u := max_eq_left hzju.le
      have hnuj : ¬ (z u < z j) := not_lt.mpr hzju.le
      have hfar' : decide (2 * z i ≤ z j) = true := decide_eq_true hfar
      simp only [hu1, hu2, hiu, hziu, hnuj, hmin, hmax, false_and, ↓reduceIte,
        getC_eq z hju, getC_eq z hij, getT_eq z hij hju, hfar']
      by_cases h2ju : 2 * z j ≤ z u
      · have hnlt : ¬ (z u < 2 * z j) := not_lt.mpr h2ju
        simp [h2ju, hnlt, evalP]
      · have hlt : z u < 2 * z j := lt_of_not_ge h2ju
        simp only [h2ju, hlt, decide_false, Bool.not_false, true_and, Bool.true_and]
        by_cases ht : z i + z u < 2 * z j
        · simp [ht, hfar]
        · simp [ht, evalP]

private noncomputable def winInd (x : Fin 4 → ℝ) : ℝ :=
  if x 0 + x 1 + x 2 < 2 * x 3 then 1 else 0

private lemma sum_perm_winInd (z : Fin 4 → ℝ)
    (hpos : 0 < z 0) (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3) :
    (∑ σ : Equiv.Perm (Fin 4), winInd (z ∘ σ)) = 6 * ((wOf z).1 : ℝ) := by
  have hfib : ∀ k : Fin 4,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 3 = k), winInd (z ∘ σ)) =
        6 * (if (∑ i : Fin 4, z i) - z k < 2 * z k then (1 : ℝ) else 0) := by
    intro k
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 3 = k),
        winInd (z ∘ σ) = if (∑ i : Fin 4, z i) - z k < 2 * z k then (1 : ℝ) else 0 := by
      intro σ hσ
      have hk : σ 3 = k := (Finset.mem_filter.mp hσ).2
      have hsum : z (σ 0) + z (σ 1) + z (σ 2) + z (σ 3) = ∑ i : Fin 4, z i := by
        rw [← Equiv.sum_comp σ z, Fin.sum_univ_four]
      unfold winInd
      simp only [Function.comp_apply, hk]
      have : z (σ 0) + z (σ 1) + z (σ 2) = (∑ i : Fin 4, z i) - z k := by linarith [hk ▸ hsum]
      rw [this]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 3 = k)).card = 6 := by
      fin_cases k <;> decide
    rw [hcard, nsmul_eq_mul]; norm_num
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 4) => σ 3)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib, Fin.sum_univ_four]
  unfold wOf
  have hno0 : ¬ (z 0 + z 1 + z 2 + z 3 - z 0 < 2 * z 0) := by linarith
  have hno1 : ¬ (z 0 + z 1 + z 2 + z 3 - z 1 < 2 * z 1) := by linarith
  simp only [hno0, hno1, ↓reduceIte, mul_zero, zero_add]
  by_cases hw2 : z 0 + z 1 + z 3 < 2 * z 2
  · have hw1 : z 0 + z 1 + z 2 < 2 * z 3 := by linarith
    have h2 : z 0 + z 1 + z 2 + z 3 - z 2 < 2 * z 2 := by linarith
    simp [hw2, hw1, h2]; norm_num
  · have h2 : ¬ (z 0 + z 1 + z 2 + z 3 - z 2 < 2 * z 2) := by linarith
    by_cases hw1 : z 0 + z 1 + z 2 < 2 * z 3
    · simp [hw2, hw1, h2]
    · simp [hw2, hw1, h2]

private lemma sum_perm_pair_fiber (g : ℝ → ℝ → ℝ → ℝ) (z : Fin 4 → ℝ)
    (i j u1 u2 : Fin 4) (hij : i ≠ j) (h1i : u1 ≠ i) (h1j : u1 ≠ j)
    (h2i : u2 ≠ i) (h2j : u2 ≠ j) (h12 : u1 ≠ u2) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (σ 0, σ 1) = (i, j)),
      g (z (σ 0)) (z (σ 1)) (z (σ 2)) * g (z (σ 0)) (z (σ 1)) (z (σ 3))) =
    2 * (g (z i) (z j) (z u1) * g (z i) (z j) (z u2)) := by
  let f1 : Fin 4 → Fin 4 := ![i, j, u1, u2]
  let f2 : Fin 4 → Fin 4 := ![i, j, u2, u1]
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f1] at hab ⊢ <;>
      first | exact absurd hab hij | exact absurd hab hij.symm
            | exact absurd hab h1i | exact absurd hab h1i.symm
            | exact absurd hab h1j | exact absurd hab h1j.symm
            | exact absurd hab h2i | exact absurd hab h2i.symm
            | exact absurd hab h2j | exact absurd hab h2j.symm
            | exact absurd hab h12 | exact absurd hab h12.symm
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f2] at hab ⊢ <;>
      first | exact absurd hab hij | exact absurd hab hij.symm
            | exact absurd hab h1i | exact absurd hab h1i.symm
            | exact absurd hab h1j | exact absurd hab h1j.symm
            | exact absurd hab h2i | exact absurd hab h2i.symm
            | exact absurd hab h2j | exact absurd hab h2j.symm
            | exact absurd hab h12 | exact absurd hab h12.symm
  let π1 : Equiv.Perm (Fin 4) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
  let π2 : Equiv.Perm (Fin 4) := Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
  have hne : π1 ≠ π2 := by
    intro h; have h2 := congrFun (congrArg DFunLike.coe h) 2
    exact h12 h2
  have hset : Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (σ 0, σ 1) = (i, j)) = {π1, π2} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h1⟩
      -- σ 2 ∈ {u1, u2} and σ 3 ∈ {u1, u2}, distinct from i, j and from each other
      have hall : ∀ k : Fin 4, k = i ∨ k = j ∨ k = u1 ∨ k = u2 := by
        have hcard : ({i, j, u1, u2} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h12]
          · simp [h1j.symm, h2j.symm]
          · simp [hij, h1i.symm, h2i.symm]
        have huniv : ({i, j, u1, u2} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard)
        intro k
        have hk : k ∈ ({i, j, u1, u2} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ k
        simpa using hk
      have h2ne0 : σ 2 ≠ i := by rw [← h0]; exact fun h => absurd (σ.injective h) (by decide)
      have h2ne1 : σ 2 ≠ j := by rw [← h1]; exact fun h => absurd (σ.injective h) (by decide)
      have h3ne0 : σ 3 ≠ i := by rw [← h0]; exact fun h => absurd (σ.injective h) (by decide)
      have h3ne1 : σ 3 ≠ j := by rw [← h1]; exact fun h => absurd (σ.injective h) (by decide)
      have h23 : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
      rcases hall (σ 2) with h2 | h2 | h2 | h2
      · exact absurd h2 h2ne0
      · exact absurd h2 h2ne1
      · rcases hall (σ 3) with h3 | h3 | h3 | h3
        · exact absurd h3 h3ne0
        · exact absurd h3 h3ne1
        · exact absurd (h2.trans h3.symm) h23
        · left; ext a; fin_cases a <;> simp [π1, f1, h0, h1, h2, h3]
      · rcases hall (σ 3) with h3 | h3 | h3 | h3
        · exact absurd h3 h3ne0
        · exact absurd h3 h3ne1
        · right; ext a; fin_cases a <;> simp [π2, f2, h0, h1, h2, h3]
        · exact absurd (h2.trans h3.symm) h23
    · rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩
  rw [hset, Finset.sum_pair hne]
  change g (z i) (z j) (z u1) * g (z i) (z j) (z u2) +
         g (z i) (z j) (z u2) * g (z i) (z j) (z u1) =
         2 * (g (z i) (z j) (z u1) * g (z i) (z j) (z u2))
  ring

private lemma sum_perm_pair (g : ℝ → ℝ → ℝ → ℝ) (z : Fin 4 → ℝ)
    (hmono : StrictMono z) (hvan : ∀ x y u, ¬ (x < y) → g x y u = 0) :
    (∑ σ : Equiv.Perm (Fin 4), g (z (σ 0)) (z (σ 1)) (z (σ 2)) * g (z (σ 0)) (z (σ 1)) (z (σ 3))) =
      2 * (g (z 0) (z 1) (z 2) * g (z 0) (z 1) (z 3) +
           g (z 0) (z 2) (z 1) * g (z 0) (z 2) (z 3) +
           g (z 0) (z 3) (z 1) * g (z 0) (z 3) (z 2) +
           g (z 1) (z 2) (z 0) * g (z 1) (z 2) (z 3) +
           g (z 1) (z 3) (z 0) * g (z 1) (z 3) (z 2) +
           g (z 2) (z 3) (z 0) * g (z 2) (z 3) (z 1)) := by
  have hzero : ∀ i j : Fin 4, ¬ (i < j) →
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (σ 0, σ 1) = (i, j)),
        g (z (σ 0)) (z (σ 1)) (z (σ 2)) * g (z (σ 0)) (z (σ 1)) (z (σ 3))) = 0 := by
    intro i j hlt
    apply Finset.sum_eq_zero
    intro σ hσ
    have hp := (Finset.mem_filter.mp hσ).2
    have h0 : σ 0 = i := congrArg Prod.fst hp
    have h1 : σ 1 = j := congrArg Prod.snd hp
    have hnotlt : ¬ (z (σ 0) < z (σ 1)) := by
      rw [h0, h1]
      exact fun h => hlt (hmono.lt_iff_lt.mp h)
    rw [hvan _ _ _ hnotlt, zero_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 4) => (σ 0, σ 1))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  rw [hzero 0 0 (by decide), hzero 1 0 (by decide), hzero 1 1 (by decide),
      hzero 2 0 (by decide), hzero 2 1 (by decide), hzero 2 2 (by decide),
      hzero 3 0 (by decide), hzero 3 1 (by decide), hzero 3 2 (by decide),
      hzero 3 3 (by decide),
      sum_perm_pair_fiber g z 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sum_perm_pair_fiber g z 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sum_perm_pair_fiber g z 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sum_perm_pair_fiber g z 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sum_perm_pair_fiber g z 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sum_perm_pair_fiber g z 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

private lemma pointwise_sorted_ineq (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p)
    (hpU : p ≤ (475 : ℝ) / 1000) (hp : minPoly p = 0)
    (z : Fin 4 → ℝ) (hpos : 0 < z 0) (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3) :
    (∑ σ : Equiv.Perm (Fin 4),
      (winInd (z ∘ σ) +
        2 * objFun p * (F0 p (z (σ 0)) (z (σ 1)) (z (σ 2)) * F0 p (z (σ 0)) (z (σ 1)) (z (σ 3))) +
        2 * (2 * objFun p - 1 / 2) *
          (F1 p (z (σ 0)) (z (σ 1)) (z (σ 2)) * F1 p (z (σ 0)) (z (σ 1)) (z (σ 3))))) ≤
    24 * objFun p := by
  have hmono : StrictMono z := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> linarith
  have hvan0 : ∀ x y u, ¬ (x < y) → F0 p x y u = 0 := by
    intro x y u h; unfold F0; simp [h]
  have hvan1 : ∀ x y u, ¬ (x < y) → F1 p x y u = 0 := by
    intro x y u h; unfold F1; simp [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_perm_winInd z hpos h01 h12 h23,
      sum_perm_pair (F0 p) z hmono hvan0,
      sum_perm_pair (F1 p) z hmono hvan1]
  set b := tupleBitsOf z
  set w := wOf z
  have hpair0 : ∀ (i j u1 u2 : Fin 4), i < j → u1 ≠ i → u1 ≠ j → u2 ≠ i → u2 ≠ j →
      2 * (F0 p (z i) (z j) (z u1) * F0 p (z i) (z j) (z u2)) =
        evalP p (pairTerm0 b i j u1 u2) / 16 := by
    intro i j u1 u2 hij h1i h1j h2i h2j
    unfold pairTerm0
    rw [getC_eq z hij]
    by_cases hfar : 2 * z i ≤ z j
    · have hnot : ¬ (z j < 2 * z i) := not_lt.mpr hfar
      have hz0 : F0 p (z i) (z j) (z u1) = 0 := by unfold F0; simp [hnot]
      simp [hfar, hz0, evalP]
    · have hclose : z j < 2 * z i := lt_of_not_ge hfar
      rw [F0_eq_evalP p z hmono hij h1i h1j hclose, F0_eq_evalP p z hmono hij h2i h2j hclose]
      simp only [hfar, decide_false, Bool.not_false, ↓reduceIte, evalP_smul4, evalP_mul4 p hp]
      norm_num; ring
  have hpair1 : ∀ (i j u1 u2 : Fin 4), i < j → u1 ≠ i → u1 ≠ j → u2 ≠ i → u2 ≠ j →
      2 * (F1 p (z i) (z j) (z u1) * F1 p (z i) (z j) (z u2)) =
        evalP p (pairTerm1 b i j u1 u2) / 36 := by
    intro i j u1 u2 hij h1i h1j h2i h2j
    unfold pairTerm1
    rw [getC_eq z hij]
    by_cases hfar : 2 * z i ≤ z j
    · rw [F1_eq_evalP p z hmono hij h1i h1j hfar, F1_eq_evalP p z hmono hij h2i h2j hfar]
      simp only [hfar, decide_true, ↓reduceIte, evalP_smul4, evalP_mul4 p hp]
      norm_num; ring
    · have hz1 : F1 p (z i) (z j) (z u1) = 0 := by unfold F1; simp [hfar]
      simp [hfar, hz1, evalP]
  have hq0 :
      2 * (F0 p (z 0) (z 1) (z 2) * F0 p (z 0) (z 1) (z 3) +
           F0 p (z 0) (z 2) (z 1) * F0 p (z 0) (z 2) (z 3) +
           F0 p (z 0) (z 3) (z 1) * F0 p (z 0) (z 3) (z 2) +
           F0 p (z 1) (z 2) (z 0) * F0 p (z 1) (z 2) (z 3) +
           F0 p (z 1) (z 3) (z 0) * F0 p (z 1) (z 3) (z 2) +
           F0 p (z 2) (z 3) (z 0) * F0 p (z 2) (z 3) (z 1)) =
      evalP p (q0Poly b) / 16 := by
    have e01 := hpair0 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e02 := hpair0 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e03 := hpair0 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e12 := hpair0 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e13 := hpair0 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e23 := hpair0 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold q0Poly
    simp only [evalP_add4]
    linarith
  have hq1 :
      2 * (F1 p (z 0) (z 1) (z 2) * F1 p (z 0) (z 1) (z 3) +
           F1 p (z 0) (z 2) (z 1) * F1 p (z 0) (z 2) (z 3) +
           F1 p (z 0) (z 3) (z 1) * F1 p (z 0) (z 3) (z 2) +
           F1 p (z 1) (z 2) (z 0) * F1 p (z 1) (z 2) (z 3) +
           F1 p (z 1) (z 3) (z 0) * F1 p (z 1) (z 3) (z 2) +
           F1 p (z 2) (z 3) (z 0) * F1 p (z 2) (z 3) (z 1)) =
      evalP p (q1Poly b) / 36 := by
    have e01 := hpair1 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e02 := hpair1 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e03 := hpair1 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e12 := hpair1 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e13 := hpair1 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e23 := hpair1 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold q1Poly
    simp only [evalP_add4]
    linarith
  rw [hq0, hq1]
  have hvalid : validBits b w = true := validBits_tupleBitsOf z hpos h01 h12 h23
  have hslack : 0 ≤ evalP p (slackPoly b w) :=
    evalP_nonneg_of_lbInt hpL hpU (lbInt_slackPoly_nonneg b w hvalid)
  unfold slackPoly at hslack
  rw [evalP_sub4, evalP_sub4, evalP_sub4, evalP_smul4, evalP_smul4, evalP_smul4,
      evalP_mul4 p hp, evalP_mul4 p hp, evalP_polyC4 p hpL hp, evalP_polyE2 p hpL hp] at hslack
  have hwconst : evalP p (1728 * (w.1 : ℤ), 0, 0, 0) = 1728 * (w.1 : ℝ) := by
    unfold evalP; push_cast; ring
  rw [hwconst] at hslack
  push_cast at hslack
  linarith

private lemma pointwise_distinct_ineq (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p)
    (hpU : p ≤ (475 : ℝ) / 1000) (hp : minPoly p = 0)
    (x : Fin 4 → ℝ) (hpos : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin 4),
      (winInd (x ∘ σ) +
        2 * objFun p * (F0 p (x (σ 0)) (x (σ 1)) (x (σ 2)) * F0 p (x (σ 0)) (x (σ 1)) (x (σ 3))) +
        2 * (2 * objFun p - 1 / 2) *
          (F1 p (x (σ 0)) (x (σ 1)) (x (σ 2)) * F1 p (x (σ 0)) (x (σ 1)) (x (σ 3))))) ≤
    24 * objFun p := by
  let τ : Equiv.Perm (Fin 4) := Tuple.sort x
  let z : Fin 4 → ℝ := x ∘ τ
  have hmono_le : Monotone z := Tuple.monotone_sort x
  have hinj_z : Function.Injective z := hinj.comp τ.injective
  have hmono : StrictMono z := hmono_le.strictMono_of_injective hinj_z
  have hreidx : ∀ f : Equiv.Perm (Fin 4) → ℝ,
      (∑ σ : Equiv.Perm (Fin 4), f σ) = ∑ σ : Equiv.Perm (Fin 4), f (τ * σ) :=
    fun f => (Equiv.sum_comp (Equiv.mulLeft τ) f).symm
  rw [hreidx]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at *
  exact pointwise_sorted_ineq p hpL hpU hp z (hpos (τ 0))
    (hmono (by decide : (0 : Fin 4) < 1))
    (hmono (by decide : (1 : Fin 4) < 2))
    (hmono (by decide : (2 : Fin 4) < 3))

/-! ### Part 4: Measure-theoretic upper bound via Fubini and atomless smoothing -/

private lemma integral_pair_prod_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (F : ℝ → ℝ → ℝ → ℝ) (hF_meas : Measurable (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2))
    (hF_bdd : ∃ M : ℝ, ∀ x y u, |F x y u| ≤ M) :
    0 ≤ ∫ x : Fin 4 → ℝ, F (x 0) (x 1) (x 2) * F (x 0) (x 1) (x 3) ∂(Measure.pi fun _ : Fin 4 => ν) := by
  let e : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun x => ((x 0, x 1), (x 2, x 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
      measurable_toFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
          ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro i; fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  have hmp_symm : MeasurePreserving e.symm ((ν.prod ν).prod (ν.prod ν))
      (Measure.pi fun _ : Fin 4 => ν) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, Fin.forall_fin_succ,
        IsEmpty.forall_iff, and_true]
      change a ∈ s 0 ∧ b ∈ s 1 ∧ c ∈ s 2 ∧ d ∈ s 3 ↔ (a ∈ s 0 ∧ b ∈ s 1) ∧ c ∈ s 2 ∧ d ∈ s 3
      tauto
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    ring
  rw [← hmp_symm.integral_comp']
  have hfunc : (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      F (e.symm q 0) (e.symm q 1) (e.symm q 2) * F (e.symm q 0) (e.symm q 1) (e.symm q 3)) =
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1.1 q.1.2 q.2.1 * F q.1.1 q.1.2 q.2.2) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  rw [hfunc]
  rcases hF_bdd with ⟨M, hM⟩
  have hmeas_prod : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      F q.1.1 q.1.2 q.2.1 * F q.1.1 q.1.2 q.2.2) := by
    have hA : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1.1 q.1.2 q.2.1) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hB : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1.1 q.1.2 q.2.2) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact hA.mul hB
  have hint : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      F q.1.1 q.1.2 q.2.1 * F q.1.1 q.1.2 q.2.2) ((ν.prod ν).prod (ν.prod ν)) := by
    refine Integrable.of_bound hmeas_prod.aestronglyMeasurable (M * M) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _ _ _) (hM _ _ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hM 0 0 0))
  rw [integral_prod _ hint]
  apply integral_nonneg
  intro ab
  change (0 : ℝ) ≤ ∫ cd : ℝ × ℝ, F ab.1 ab.2 cd.1 * F ab.1 ab.2 cd.2 ∂(ν.prod ν)
  rw [integral_prod_mul (μ := ν) (ν := ν) (fun c => F ab.1 ab.2 c) (fun d => F ab.1 ab.2 d)]
  exact mul_self_nonneg _

private lemma measure_pi_eq_zero_of_atomless (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hatom : ∀ a : ℝ, ν {a} = 0) {i j : Fin 4} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin 4 => ν) {x : Fin 4 → ℝ | x i = x j} = 0 := by
  let proj : (Fin 4 → ℝ) → ℝ × ℝ := fun x => (x i, x j)
  have hproj_meas : Measurable proj := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmap : Measure.map proj (Measure.pi fun _ : Fin 4 => ν) = ν.prod ν := by
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hproj_meas (hs.prod ht)]
    let f : Fin 4 → Set ℝ := fun k => if k = i then s else if k = j then t else univ
    have hpre : proj ⁻¹' (s ×ˢ t) = Set.univ.pi f := by
      ext x
      simp only [mem_preimage, mem_prod, mem_univ_pi, proj, f]
      constructor
      · rintro ⟨hi, hj⟩ k
        split_ifs with h1 h2
        · subst h1; exact hi
        · subst h2; exact hj
        · trivial
      · intro h
        refine ⟨?_, ?_⟩
        · have hi := h i; simp at hi; exact hi
        · have hj := h j; simp [hij.symm] at hj; exact hj
    rw [hpre, Measure.pi_pi]
    have h1 : ∀ k : Fin 4, ν (f k) = if k = i then ν s else if k = j then ν t else 1 := by
      intro k; simp only [f]; split_ifs <;> simp [measure_univ]
    simp_rw [h1]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_four] <;> ring
  have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have heq : {x : Fin 4 → ℝ | x i = x j} = proj ⁻¹' {q : ℝ × ℝ | q.1 = q.2} := rfl
  rw [heq, ← Measure.map_apply hproj_meas hdiag, hmap, Measure.prod_apply hdiag]
  have hzero : ∀ a : ℝ, ν (Prod.mk a ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
    intro a
    have hset : Prod.mk a ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {a} := by
      ext b; simp [eq_comm]
    rw [hset, hatom a]
  simp_rw [hzero]
  simp

private lemma upper_bound_atomless (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p)
    (hpU : p ≤ (475 : ℝ) / 1000) (hp : minPoly p = 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) (hatom : ∀ a : ℝ, ν {a} = 0) :
    OMA.S_arxiv_2412_15179.probIneq ν ≤ ENNReal.ofReal (objFun p) := by
  let π : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => ν
  have : IsProbabilityMeasure π := inferInstance
  let c0 : ℝ := 2 * objFun p
  let c1 : ℝ := 2 * (2 * objFun p - 1 / 2)
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; linarith [objFun_pos p hpL hpU]
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; linarith [two_objFun_sub_half_pos p hpL hpU hp]
  let g0 : (Fin 4 → ℝ) → ℝ := fun x => F0 p (x 0) (x 1) (x 2) * F0 p (x 0) (x 1) (x 3)
  let g1 : (Fin 4 → ℝ) → ℝ := fun x => F1 p (x 0) (x 1) (x 2) * F1 p (x 0) (x 1) (x 3)
  let H : (Fin 4 → ℝ) → ℝ := fun x => winInd x + c0 * g0 x + c1 * g1 x
  have hW_set : MeasurableSet {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3} :=
    measurableSet_lt (((measurable_pi_apply 0).add (measurable_pi_apply 1)).add
      (measurable_pi_apply 2)) (measurable_const.mul (measurable_pi_apply 3))
  have hW_meas : Measurable winInd := Measurable.ite hW_set measurable_const measurable_const
  have hW_int : Integrable winInd π := by
    refine Integrable.of_bound hW_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    unfold winInd; split_ifs <;> norm_num
  have hg0_meas : Measurable g0 := by
    have hA : Measurable (fun x : Fin 4 → ℝ => F0 p (x 0) (x 1) (x 2)) :=
      (measurable_F0 p).comp (f := fun x : Fin 4 → ℝ => ((x 0, x 1), x 2))
        (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2))
    have hB : Measurable (fun x : Fin 4 → ℝ => F0 p (x 0) (x 1) (x 3)) :=
      (measurable_F0 p).comp (f := fun x : Fin 4 → ℝ => ((x 0, x 1), x 3))
        (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 3))
    exact hA.mul hB
  have hg1_meas : Measurable g1 := by
    have hA : Measurable (fun x : Fin 4 → ℝ => F1 p (x 0) (x 1) (x 2)) :=
      (measurable_F1 p).comp (f := fun x : Fin 4 → ℝ => ((x 0, x 1), x 2))
        (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2))
    have hB : Measurable (fun x : Fin 4 → ℝ => F1 p (x 0) (x 1) (x 3)) :=
      (measurable_F1 p).comp (f := fun x : Fin 4 → ℝ => ((x 0, x 1), x 3))
        (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 3))
    exact hA.mul hB
  rcases F0_bdd p with ⟨M0, hM0⟩
  rcases F1_bdd p with ⟨M1, hM1⟩
  have hg0_int : Integrable g0 π := by
    refine Integrable.of_bound hg0_meas.aestronglyMeasurable (M0 * M0) (ae_of_all _ fun x => ?_)
    simp only [g0, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM0 _ _ _) (hM0 _ _ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hM0 0 0 0))
  have hg1_int : Integrable g1 π := by
    refine Integrable.of_bound hg1_meas.aestronglyMeasurable (M1 * M1) (ae_of_all _ fun x => ?_)
    simp only [g1, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM1 _ _ _) (hM1 _ _ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hM1 0 0 0))
  have hH_int : Integrable H π := (hW_int.add (hg0_int.const_mul c0)).add (hg1_int.const_mul c1)
  let ePerm : Equiv.Perm (Fin 4) → ((Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ)) := fun σ =>
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ.symm
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp
      measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
      measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (σ.symm i) }
  have hmp_perm : ∀ σ : Equiv.Perm (Fin 4), MeasurePreserving (ePerm σ) π π := by
    intro σ
    refine ⟨(ePerm σ).measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (ePerm σ).measurable (MeasurableSet.univ_pi hs)]
    have hpre : ePerm σ ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => s (σ.symm i)) := by
      ext x; simp only [mem_preimage, mem_univ_pi, ePerm, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.comp_apply]
      exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => by simpa using h (σ i)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp σ.symm (fun i => ν (s i))
  have hperm_eq : ∀ σ : Equiv.Perm (Fin 4), ∫ x, H (x ∘ σ) ∂π = ∫ x, H x ∂π := fun σ =>
    (hmp_perm σ).integral_comp' H
  have hH_perm_int : ∀ σ : Equiv.Perm (Fin 4), Integrable (fun x => H (x ∘ σ)) π := fun σ =>
    (hmp_perm σ).integrable_comp_of_integrable hH_int
  have hae_pos : ∀ᵐ x ∂π, ∀ i : Fin 4, 0 < x i := by
    rw [ae_all_iff]
    intro i
    have hmeas_i : MeasurePreserving (Function.eval i) π ν :=
      measurePreserving_eval (fun _ : Fin 4 => ν) i
    have hnull : π {x : Fin 4 → ℝ | ¬ (0 < x i)} = 0 := by
      have hset : {x : Fin 4 → ℝ | ¬ (0 < x i)} = Function.eval i ⁻¹' Iic 0 := by
        ext x; simp [not_lt]
      rw [hset, hmeas_i.measure_preimage measurableSet_Iic.nullMeasurableSet, hpos]
    exact ae_iff.mpr hnull
  have hae_inj : ∀ᵐ x ∂π, Function.Injective x := by
    have hall : ∀ᵐ x ∂π, ∀ i j : Fin 4, i ≠ j → x i ≠ x j := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun x h => absurd hij h
      · have hnull : π {x : Fin 4 → ℝ | ¬ (x i ≠ x j)} = 0 := by
          simpa only [Classical.not_not] using measure_pi_eq_zero_of_atomless ν hatom hij
        filter_upwards [ae_iff.mpr hnull] with x hx _
        exact hx
    filter_upwards [hall] with x hx i j hxy
    by_contra hne
    exact hx i j hne hxy
  have hae_bound : ∀ᵐ x ∂π, (∑ σ : Equiv.Perm (Fin 4), H (x ∘ σ)) ≤ 24 * objFun p := by
    filter_upwards [hae_pos, hae_inj] with x hpx hinjx
    exact pointwise_distinct_ineq p hpL hpU hp x hpx hinjx
  have hsum_int : (∫ x, (∑ σ : Equiv.Perm (Fin 4), H (x ∘ σ)) ∂π) = 24 * ∫ x, H x ∂π := by
    rw [integral_finsetSum _ (fun σ _ => hH_perm_int σ)]
    simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hle24 : 24 * ∫ x, H x ∂π ≤ 24 * objFun p := by
    rw [← hsum_int]
    calc ∫ x, (∑ σ : Equiv.Perm (Fin 4), H (x ∘ σ)) ∂π
        ≤ ∫ _x, (24 * objFun p) ∂π :=
          integral_mono_ae (integrable_finsetSum _ fun σ _ => hH_perm_int σ)
            (integrable_const _) hae_bound
      _ = 24 * objFun p := by simp
  have hH_le : ∫ x, H x ∂π ≤ objFun p := by linarith
  have h0_nn : 0 ≤ ∫ x, g0 x ∂π := integral_pair_prod_nonneg ν (F0 p) (measurable_F0 p) ⟨M0, hM0⟩
  have h1_nn : 0 ≤ ∫ x, g1 x ∂π := integral_pair_prod_nonneg ν (F1 p) (measurable_F1 p) ⟨M1, hM1⟩
  have hH_eq : ∫ x, H x ∂π = (∫ x, winInd x ∂π) + c0 * (∫ x, g0 x ∂π) + c1 * (∫ x, g1 x ∂π) := by
    have hstep1 := integral_add (μ := π) (hW_int.add (hg0_int.const_mul c0)) (hg1_int.const_mul c1)
    have hstep2 := integral_add (μ := π) hW_int (hg0_int.const_mul c0)
    change ∫ x, (winInd x + c0 * g0 x) + c1 * g1 x ∂π =
      (∫ x, winInd x + c0 * g0 x ∂π) + ∫ x, c1 * g1 x ∂π at hstep1
    change ∫ x, winInd x + c0 * g0 x ∂π =
      (∫ x, winInd x ∂π) + ∫ x, c0 * g0 x ∂π at hstep2
    change ∫ x, (winInd x + c0 * g0 x) + c1 * g1 x ∂π = _
    rw [hstep1, hstep2, integral_const_mul, integral_const_mul]
  have hW_le : ∫ x, winInd x ∂π ≤ objFun p := by
    have : 0 ≤ c0 * (∫ x, g0 x ∂π) := mul_nonneg hc0 h0_nn
    have : 0 ≤ c1 * (∫ x, g1 x ∂π) := mul_nonneg hc1 h1_nn
    linarith
  have hW_eq : ∫ x, winInd x ∂π = (π {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3}).toReal := by
    have hind : winInd = Set.indicator {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3} (fun _ => (1 : ℝ)) := by
      ext x; unfold winInd Set.indicator; simp
    rw [hind, integral_indicator_const _ hW_set, smul_eq_mul, mul_one]
    rfl
  rw [hW_eq] at hW_le
  change π {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3} ≤ ENNReal.ofReal (objFun p)
  rw [← ENNReal.ofReal_toReal (measure_ne_top π _)]
  exact ENNReal.ofReal_le_ofReal hW_le

private lemma upper_bound_general (p : ℝ) (hpL : (474 : ℝ) / 1000 ≤ p)
    (hpU : p ≤ (475 : ℝ) / 1000) (hp : minPoly p = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0) :
    OMA.S_arxiv_2412_15179.probIneq μ ≤ ENNReal.ofReal (objFun p) := by
  let uMeas : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have huMeas_prob : IsProbabilityMeasure uMeas := by
    constructor
    simp [uMeas, Real.volume_Ioo]
  let πμ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => μ
  let πu : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => uMeas
  have : IsProbabilityMeasure πμ := inferInstance
  have : IsProbabilityMeasure πu := inferInstance
  let A : ℕ → Set (Fin 4 → ℝ) := fun n =>
    {x : Fin 4 → ℝ | x 0 + x 1 + x 2 + 3 / ((n : ℝ) + 1) < 2 * x 3}
  have hA_mono : Monotone A := by
    intro m n hmn x hx
    change x 0 + x 1 + x 2 + 3 / ((m : ℝ) + 1) < 2 * x 3 at hx
    change x 0 + x 1 + x 2 + 3 / ((n : ℝ) + 1) < 2 * x 3
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 3 / ((n : ℝ) + 1) ≤ 3 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) h1 h2
    linarith
  have hA_union : (⋃ n : ℕ, A n) = {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3} := by
    ext x
    simp only [mem_iUnion, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 3 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (3 / (2 * x 3 - (x 0 + x 1 + x 2)))
      refine ⟨n, ?_⟩
      have hgap : 0 < 2 * x 3 - (x 0 + x 1 + x 2) := by linarith
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 3 / (2 * x 3 - (x 0 + x 1 + x 2)) < (n : ℝ) + 1 := by linarith
      have hmul : 3 < ((n : ℝ) + 1) * (2 * x 3 - (x 0 + x 1 + x 2)) :=
        (div_lt_iff₀ hgap).mp hlt
      have hdiv : 3 / ((n : ℝ) + 1) < 2 * x 3 - (x 0 + x 1 + x 2) :=
        (div_lt_iff₀ hnpos).mpr (by linarith)
      linarith
  have hA_bound : ∀ n : ℕ, πμ (A n) ≤ ENNReal.ofReal (objFun p) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let f : ℝ × ℝ → ℝ := fun q => q.1 + ε * q.2
    have hf_meas : Measurable f := measurable_fst.add (measurable_const.mul measurable_snd)
    let ν : Measure ℝ := Measure.map f (μ.prod uMeas)
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf_meas.aemeasurable
    have hν_pos : ν (Iic 0) = 0 := by
      rw [Measure.map_apply hf_meas measurableSet_Iic]
      have hsub : f ⁻¹' Iic 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) := by
        intro ⟨x, u⟩ hxu
        simp only [mem_preimage, mem_Iic, f] at hxu
        by_cases hx : x < 0
        · exact Or.inl ⟨hx, trivial⟩
        · right
          refine ⟨trivial, fun hu => ?_⟩
          have hx0 : 0 ≤ x := not_lt.mp hx
          have hu0 : 0 < u := hu.1
          nlinarith
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, hμ0, zero_mul]
      · rw [Measure.prod_prod]
        have huc : uMeas (Ioo (0 : ℝ) 1)ᶜ = 0 := by
          simp [uMeas, Measure.restrict_apply measurableSet_Ioo.compl]
        rw [huc, mul_zero]
    have hν_atom : ∀ a : ℝ, ν {a} = 0 := by
      intro a
      rw [Measure.map_apply hf_meas (measurableSet_singleton a),
          Measure.prod_apply (hf_meas (measurableSet_singleton a))]
      have hsec : ∀ x : ℝ, uMeas (Prod.mk x ⁻¹' (f ⁻¹' {a})) = 0 := by
        intro x
        have hset : Prod.mk x ⁻¹' (f ⁻¹' {a}) = {(a - x) / ε} := by
          ext u
          simp only [mem_preimage, mem_singleton_iff, f]
          constructor
          · intro h; field_simp [hε.ne']; linarith
          · intro h; rw [h]; field_simp [hε.ne']; ring
        rw [hset]
        exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) (by simp)) bot_le
      simp_rw [hsec]
      simp
    have hupper := upper_bound_atomless p hpL hpU hp ν hν_pos hν_atom
    let F4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q i => q.1 i + ε * q.2 i
    have hF4_meas : Measurable F4 := by
      rw [measurable_pi_iff]
      intro i
      exact ((measurable_pi_apply i).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    have hmap4 : Measure.map F4 (πμ.prod πu) = Measure.pi fun _ : Fin 4 => ν := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hF4_meas (MeasurableSet.univ_pi hs)]
      let e4 : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ≃ᵐ (Fin 4 → ℝ × ℝ) :=
        { toFun := fun q i => (q.1 i, q.2 i)
          invFun := fun r => (fun i => (r i).1, fun i => (r i).2)
          left_inv := fun ⟨x, u⟩ => rfl
          right_inv := fun r => rfl
          measurable_toFun := by
            rw [measurable_pi_iff]
            intro i
            exact ((measurable_pi_apply i).comp measurable_fst).prodMk
              ((measurable_pi_apply i).comp measurable_snd)
          measurable_invFun :=
            (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
              (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)) }
      have he4_mp : Measure.map e4 (πμ.prod πu) = Measure.pi fun _ : Fin 4 => μ.prod uMeas := by
        have hrev : Measure.map e4.symm (Measure.pi fun _ : Fin 4 => μ.prod uMeas) = πμ.prod πu := by
          symm
          refine Measure.prod_eq fun U V hU hV => ?_
          have hbox : ∀ (a b : Fin 4 → Set ℝ), (∀ i, MeasurableSet (a i)) → (∀ i, MeasurableSet (b i)) →
              Measure.map e4.symm (Measure.pi fun _ : Fin 4 => μ.prod uMeas)
                  (Set.univ.pi a ×ˢ Set.univ.pi b) =
                (πμ.prod πu) (Set.univ.pi a ×ˢ Set.univ.pi b) := by
            intro a b ha hb
            rw [Measure.map_apply e4.symm.measurable
                ((MeasurableSet.univ_pi ha).prod (MeasurableSet.univ_pi hb))]
            have hpre : e4.symm ⁻¹' (Set.univ.pi a ×ˢ Set.univ.pi b) =
                Set.univ.pi fun i => a i ×ˢ b i := by
              ext r; simp [e4, forall_and]
            rw [hpre, Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
            simp_rw [Measure.prod_prod]
            exact Finset.prod_mul_distrib
          let M := Measure.map e4.symm (Measure.pi fun _ : Fin 4 => μ.prod uMeas)
          have hfixV : ∀ (b : Fin 4 → Set ℝ), (∀ i, MeasurableSet (b i)) →
              M (U ×ˢ Set.univ.pi b) = πμ U * πu (Set.univ.pi b) := by
            intro b hb
            let B := Set.univ.pi b
            let M1 : Measure (Fin 4 → ℝ) := Measure.map Prod.fst (M.restrict (univ ×ˢ B))
            let M2 : Measure (Fin 4 → ℝ) := πu B • πμ
            have hM1_eq : ∀ S, MeasurableSet S → M1 S = M (S ×ˢ B) := by
              intro S hS
              rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
              congr 1; ext ⟨x, y⟩; simp
            have hM_eq : M1 = M2 := by
              by_cases hB0 : πu B = 0
              · have htot : M1 univ = 0 := by
                  rw [hM1_eq univ MeasurableSet.univ]
                  have h1 := hbox (fun _ => univ) b (fun _ => MeasurableSet.univ) hb
                  have huniv_pi : Set.univ.pi (fun _ : Fin 4 => (univ : Set ℝ)) = univ := by
                    ext y; simp
                  rw [huniv_pi] at h1
                  rw [h1, Measure.prod_prod, hB0, mul_zero]
                ext S hS
                have hle : M1 S ≤ M1 univ := measure_mono (subset_univ S)
                rw [htot, nonpos_iff_eq_zero] at hle
                simp [M2, hB0, hle]
              · have hBtop : πu B ≠ ⊤ := measure_ne_top πu B
                have hM1_scale : ((πu B)⁻¹ • M1) = πμ := by
                  symm
                  refine Measure.pi_eq fun a ha => ?_
                  rw [Measure.smul_apply, smul_eq_mul, hM1_eq _ (MeasurableSet.univ_pi ha)]
                  have h1 := hbox a b ha hb
                  rw [h1, Measure.prod_prod, ← mul_assoc, mul_comm (πu B)⁻¹ _, mul_assoc,
                      ENNReal.inv_mul_cancel hB0 hBtop, mul_one, Measure.pi_pi]
                show M1 = πu B • πμ
                rw [← hM1_scale, smul_smul, ENNReal.mul_inv_cancel hB0 hBtop, one_smul]
            have hval := congrArg (fun m : Measure (Fin 4 → ℝ) => m U) hM_eq
            rw [hM1_eq U hU] at hval
            simpa only [M2, Measure.smul_apply, smul_eq_mul, mul_comm] using hval
          let N1 : Measure (Fin 4 → ℝ) := Measure.map Prod.snd (M.restrict (U ×ˢ univ))
          let N2 : Measure (Fin 4 → ℝ) := πμ U • πu
          have hN1_eq : ∀ T, MeasurableSet T → N1 T = M (U ×ˢ T) := by
            intro T hT
            rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
            congr 1; ext ⟨x, y⟩; simp [and_comm]
          have hN_eq : N1 = N2 := by
            by_cases hU0 : πμ U = 0
            · have htot : N1 univ = 0 := by
                rw [hN1_eq univ MeasurableSet.univ]
                have h1 := hfixV (fun _ => univ) (fun _ => MeasurableSet.univ)
                have huniv_pi : Set.univ.pi (fun _ : Fin 4 => (univ : Set ℝ)) = univ := by
                  ext y; simp
                rw [huniv_pi, hU0, zero_mul] at h1
                exact h1
              ext T hT
              have hle : N1 T ≤ N1 univ := measure_mono (subset_univ T)
              rw [htot, nonpos_iff_eq_zero] at hle
              simp [N2, hU0, hle]
            · have hUtop : πμ U ≠ ⊤ := measure_ne_top πμ U
              have hN1_scale : ((πμ U)⁻¹ • N1) = πu := by
                symm
                refine Measure.pi_eq fun b hb => ?_
                rw [Measure.smul_apply, smul_eq_mul, hN1_eq _ (MeasurableSet.univ_pi hb),
                    hfixV b hb, Measure.pi_pi, ← mul_assoc, ENNReal.inv_mul_cancel hU0 hUtop, one_mul]
              show N1 = πμ U • πu
              rw [← hN1_scale, smul_smul, ENNReal.mul_inv_cancel hU0 hUtop, one_smul]
          have hval := congrArg (fun m : Measure (Fin 4 → ℝ) => m V) hN_eq
          rw [hN1_eq V hV] at hval
          simpa only [N2, Measure.smul_apply, smul_eq_mul] using hval
        rw [← hrev, Measure.map_map e4.measurable e4.symm.measurable]
        have hid : (e4 ∘ e4.symm) = id := by funext r; rfl
        rw [hid, Measure.map_id]
      have hpre4 : F4 ⁻¹' Set.univ.pi s = e4 ⁻¹' Set.univ.pi (fun i => f ⁻¹' s i) := by
        ext ⟨x, u⟩; simp [F4, e4, f]
      rw [hpre4, ← Measure.map_apply e4.measurable
          (MeasurableSet.univ_pi fun i => hf_meas (hs i)), he4_mp, Measure.pi_pi]
      congr 1; ext i
      rw [Measure.map_apply hf_meas (hs i)]
    have hwin_meas : MeasurableSet {y : Fin 4 → ℝ | y 0 + y 1 + y 2 < 2 * y 3} :=
      measurableSet_lt (((measurable_pi_apply 0).add (measurable_pi_apply 1)).add
        (measurable_pi_apply 2)) (measurable_const.mul (measurable_pi_apply 3))
    have hsub4 : A n ×ˢ Set.univ.pi (fun _ : Fin 4 => Ioo (0 : ℝ) 1) ⊆
        F4 ⁻¹' {y : Fin 4 → ℝ | y 0 + y 1 + y 2 < 2 * y 3} := by
      intro ⟨x, u⟩ ⟨hx, hu⟩
      simp only [mem_preimage, Set.mem_ofPred_eq, F4]
      simp only [Set.mem_ofPred_eq, A] at hx
      have hu0 := hu 0 trivial; have hu1 := hu 1 trivial
      have hu2 := hu 2 trivial; have hu3 := hu 3 trivial
      have h3e : ε * u 0 + ε * u 1 + ε * u 2 < 3 / ((n : ℝ) + 1) := by
        have h0' : ε * u 0 < ε := mul_lt_of_lt_one_right hε hu0.2
        have h1' : ε * u 1 < ε := mul_lt_of_lt_one_right hε hu1.2
        have h2' : ε * u 2 < ε := mul_lt_of_lt_one_right hε hu2.2
        have h3' : 3 * ε = 3 / ((n : ℝ) + 1) := by unfold ε; ring
        linarith
      have h3pos : 0 < 2 * (ε * u 3) := by have := hu3.1; positivity
      linarith
    have hpi_Ioo : πu (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1) = 1 := by
      rw [Measure.pi_pi]
      have h1 : uMeas (Ioo (0 : ℝ) 1) = 1 := by
        simp [uMeas, Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
      simp [h1]
    calc πμ (A n)
        = (πμ.prod πu) (A n ×ˢ Set.univ.pi (fun _ : Fin 4 => Ioo (0 : ℝ) 1)) := by
          rw [Measure.prod_prod, hpi_Ioo, mul_one]
      _ ≤ (πμ.prod πu) (F4 ⁻¹' {y : Fin 4 → ℝ | y 0 + y 1 + y 2 < 2 * y 3}) :=
          measure_mono hsub4
      _ = OMA.S_arxiv_2412_15179.probIneq ν := by
          unfold OMA.S_arxiv_2412_15179.probIneq
          rw [← hmap4, Measure.map_apply hF4_meas hwin_meas]
      _ ≤ ENNReal.ofReal (objFun p) := hupper
  unfold OMA.S_arxiv_2412_15179.probIneq
  change πμ {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3} ≤ ENNReal.ofReal (objFun p)
  rw [← hA_union, hA_mono.measure_iUnion]
  exact iSup_le hA_bound

/-! ### Part 5: Lower bound construction via truncated self-similar geometric clusters -/

private lemma card_triples_gt_min (M : ℕ) :
    2 * M ^ 3 ≤ 3 * (Finset.univ.filter fun t : Fin M × Fin M × Fin M =>
      t.1 < t.2.2 ∨ t.2.1 < t.2.2).card + 6 * M ^ 2 := by
  let S0 := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.1 < t.2.1 ∧ t.1 < t.2.2
  let S1 := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.2.1 < t.1 ∧ t.2.1 < t.2.2
  let S2 := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.2.2 < t.1 ∧ t.2.2 < t.2.1
  let W := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.1 < t.2.2 ∨ t.2.1 < t.2.2
  let D := Finset.univ.filter fun t : Fin M × Fin M × Fin M =>
    t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2
  have hS01 : S0.card = S1.card := by
    refine Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2⟩
    · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    · intro ⟨a, b, c⟩ ht; refine ⟨(b, a, c), ?_, rfl⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2⟩
  have hS02 : S0.card = S2.card := by
    refine Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1)) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht; simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2, ht.1⟩
    · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
    · intro ⟨a, b, c⟩ ht; refine ⟨(c, b, a), ?_, rfl⟩
      simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2, ht.1⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b, c⟩ h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact lt_asymm h0.1 h1.1
  have hsubW : S0 ∪ S1 ⊆ W := by
    intro ⟨a, b, c⟩ ht
    simp only [Finset.mem_union, S0, S1, W, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hW_ge : 2 * S0.card ≤ W.card := by
    have := Finset.card_le_card hsubW
    rw [Finset.card_union_of_disjoint hdisj, ← hS01] at this
    omega
  have hcover : (Finset.univ : Finset (Fin M × Fin M × Fin M)) ⊆ S0 ∪ S1 ∪ S2 ∪ D := by
    intro ⟨a, b, c⟩ _
    simp only [Finset.mem_union, S0, S1, S2, D, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : a = b
    · exact Or.inr (Or.inl h1)
    by_cases h2 : a = c
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : b = c
    · exact Or.inr (Or.inr (Or.inr h3))
    rcases lt_or_gt_of_ne h1 with hab | hba <;>
    rcases lt_or_gt_of_ne h2 with hac | hca <;>
    rcases lt_or_gt_of_ne h3 with hbc | hcb
    · exact Or.inl (Or.inl (Or.inl ⟨hab, hac⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hab, hac⟩))
    · exact absurd (lt_trans hab hbc) (not_lt.mpr hca.le)
    · exact Or.inl (Or.inr ⟨hca, hcb⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hba, hbc⟩))
    · exact absurd (lt_trans hba hac) (not_lt.mpr hcb.le)
    · exact Or.inl (Or.inl (Or.inr ⟨hba, hbc⟩))
    · exact Or.inl (Or.inr ⟨hca, hcb⟩)
  have hD_le : D.card ≤ 3 * M ^ 2 := by
    let D1 := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.1 = t.2.1
    let D2 := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.1 = t.2.2
    let D3 := Finset.univ.filter fun t : Fin M × Fin M × Fin M => t.2.1 = t.2.2
    have hDsub : D ⊆ D1 ∪ D2 ∪ D3 := by
      intro t ht; simp only [D, D1, D2, D3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢; tauto
    have hD1 : D1.card = M ^ 2 := by
      have hbij : D1.card = (Finset.univ : Finset (Fin M × Fin M)).card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
          simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext (by rw [← h1, ← h2, h.1]) h.2)
        · intro ⟨a, c⟩ _
          exact ⟨(a, a, c), by simp [D1], rfl⟩
      rw [hbij]; simp [sq]
    have hD2 : D2.card = M ^ 2 := by
      have hbij : D2.card = (Finset.univ : Finset (Fin M × Fin M)).card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
          simp only [D2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2 (by rw [← h1, ← h2, h.1]))
        · intro ⟨a, b⟩ _
          exact ⟨(a, b, a), by simp [D2], rfl⟩
      rw [hbij]; simp [sq]
    have hD3 : D3.card = M ^ 2 := by
      have hbij : D3.card = (Finset.univ : Finset (Fin M × Fin M)).card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
          simp only [D3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2 (by rw [← h1, ← h2, h.2]))
        · intro ⟨a, b⟩ _
          exact ⟨(a, b, b), by simp [D3], rfl⟩
      rw [hbij]; simp [sq]
    have hle := Finset.card_le_card hDsub
    calc D.card ≤ (D1 ∪ D2 ∪ D3).card := hle
      _ ≤ (D1 ∪ D2).card + D3.card := Finset.card_union_le _ _
      _ ≤ D1.card + D2.card + D3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 3 * M ^ 2 := by rw [hD1, hD2, hD3]; ring
  have htot := Finset.card_le_card hcover
  have huniv : (Finset.univ : Finset (Fin M × Fin M × Fin M)).card = M ^ 3 := by
    simp [pow_succ, mul_assoc]
  rw [huniv] at htot
  have hub : (S0 ∪ S1 ∪ S2 ∪ D).card ≤ 3 * S0.card + D.card := by
    calc (S0 ∪ S1 ∪ S2 ∪ D).card
        ≤ (S0 ∪ S1 ∪ S2).card + D.card := Finset.card_union_le _ _
      _ ≤ (S0 ∪ S1).card + S2.card + D.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S0.card + S1.card + S2.card + D.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ = 3 * S0.card + D.card := by rw [← hS01, ← hS02]; ring
  change 2 * M ^ 3 ≤ 3 * W.card + 6 * M ^ 2
  omega

private lemma fin_sum_four_equiv {α : Type*} [Fintype α] (F : (Fin 4 → α) → ℝ) :
    (∑ t : Fin 4 → α, F t) = ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F ![a, b, c, d] := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    { toFun := fun t => (t 0, t 1, t 2, t 3)
      invFun := fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]
      left_inv := fun t => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e F (fun q => F ![q.1, q.2.1, q.2.2.1, q.2.2.2]) (fun t => by
    congr 1; funext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type]

private lemma sum_four_move_d {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d) =
      ∑ d : α, ∑ a : α, ∑ b : α, ∑ c : α, F a b c d := by
  trans (∑ a : α, ∑ b : α, ∑ d : α, ∑ c : α, F a b c d)
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  trans (∑ a : α, ∑ d : α, ∑ b : α, ∑ c : α, F a b c d)
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  exact Finset.sum_comm

private lemma sum_filter_four_prod {α : Type*} [Fintype α]
    (P1 P2 P3 : α → α → Prop)
    [DecidablePred fun t : Fin 4 → α => P1 (t 3) (t 0) ∧ P2 (t 3) (t 1) ∧ P3 (t 3) (t 2)]
    [∀ d a, Decidable (P1 d a)] [∀ d b, Decidable (P2 d b)] [∀ d c, Decidable (P3 d c)]
    (w : α → ℝ) :
    (∑ t ∈ Finset.univ.filter
        (fun t : Fin 4 → α => P1 (t 3) (t 0) ∧ P2 (t 3) (t 1) ∧ P3 (t 3) (t 2)),
        ∏ i : Fin 4, w (t i)) =
      ∑ d : α, w d * (∑ a : α, if P1 d a then w a else 0) *
        (∑ b : α, if P2 d b then w b else 0) * (∑ c : α, if P3 d c then w c else 0) := by
  rw [Finset.sum_filter, fin_sum_four_equiv]
  have h1 : ∀ a b c d : α,
      (if P1 (![a, b, c, d] 3) (![a, b, c, d] 0) ∧ P2 (![a, b, c, d] 3) (![a, b, c, d] 1) ∧
          P3 (![a, b, c, d] 3) (![a, b, c, d] 2) then ∏ i : Fin 4, w (![a, b, c, d] i) else 0) =
      (if P1 d a then w a else 0) * (if P2 d b then w b else 0) *
        (if P3 d c then w c else 0) * w d := by
    intro a b c d
    have hprod : (∏ i : Fin 4, w (![a, b, c, d] i)) = w a * w b * w c * w d := by
      simp [Fin.prod_univ_four]
    by_cases h1 : P1 d a <;> by_cases h2 : P2 d b <;> by_cases h3 : P3 d c
    · rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos h2, if_pos h3, hprod]
    · rw [if_neg (fun h => h3 h.2.2), if_neg h3]; ring
    · rw [if_neg (fun h => h2 h.2.1), if_neg h2]; ring
    · rw [if_neg (fun h => h2 h.2.1), if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
  simp_rw [h1]
  rw [sum_four_move_d]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma sum_filter_four_split {α : Type*} [Fintype α]
    (P0 : α → α → Prop) (Q : α → α → α → Prop)
    [DecidablePred fun t : Fin 4 → α => P0 (t 3) (t 0) ∧ Q (t 3) (t 1) (t 2)]
    [∀ d a, Decidable (P0 d a)] [∀ d b c, Decidable (Q d b c)]
    (w : α → ℝ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin 4 → α => P0 (t 3) (t 0) ∧ Q (t 3) (t 1) (t 2)),
        ∏ i : Fin 4, w (t i)) =
      ∑ d : α, (∑ a : α, if P0 d a then w a else 0) *
        (∑ b : α, ∑ c : α, if Q d b c then w b * w c * w d else 0) := by
  rw [Finset.sum_filter, fin_sum_four_equiv]
  have h1 : ∀ a b c d : α,
      (if P0 (![a, b, c, d] 3) (![a, b, c, d] 0) ∧
          Q (![a, b, c, d] 3) (![a, b, c, d] 1) (![a, b, c, d] 2)
        then ∏ i : Fin 4, w (![a, b, c, d] i) else 0) =
      (if P0 d a then w a else 0) * (if Q d b c then w b * w c * w d else 0) := by
    intro a b c d
    have hprod : (∏ i : Fin 4, w (![a, b, c, d] i)) = w a * (w b * w c * w d) := by
      simp [Fin.prod_univ_four]; ring
    by_cases hp : P0 d a <;> by_cases hq : Q d b c
    · rw [if_pos ⟨hp, hq⟩, if_pos hp, if_pos hq, hprod]
    · rw [if_neg (fun h => hq h.2), if_neg hq]; ring
    · rw [if_neg (fun h => hp h.1), if_neg hp]; ring
    · rw [if_neg (fun h => hp h.1), if_neg hp]; ring
  simp_rw [h1]
  rw [sum_four_move_d]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma lower_bound_for_p (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ENNReal.ofReal (objFun p) ≤
      ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Iio 0) = 0),
        OMA.S_arxiv_2412_15179.probIneq μ := by
  set L := ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Iio 0) = 0),
    OMA.S_arxiv_2412_15179.probIneq μ
  have hp4_lt : p ^ 4 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  suffices happrox : ∀ K M : ℕ, 1 ≤ K → 3 ≤ M →
      ENNReal.ofReal
        ((1 - p) * (p ^ 3 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 3 * p ^ K / (1 - p)) +
         3 * (1 - p) ^ 2 * (p ^ 2 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 2 * p ^ K / (1 - p)) +
         3 * (1 - p) ^ 3 * (2 / 3 - 2 / (M : ℝ)) *
           (p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p))) ≤ L by
    have hK_lim : Tendsto (fun n : ℕ =>
        (1 - p) * (p ^ 3 * (1 - p ^ (4 * (n + 1))) / (1 - p ^ 4) - 3 * p ^ (n + 1) / (1 - p)) +
        3 * (1 - p) ^ 2 * (p ^ 2 * (1 - p ^ (4 * (n + 1))) / (1 - p ^ 4) - 2 * p ^ (n + 1) / (1 - p)) +
        3 * (1 - p) ^ 3 * (2 / 3 - 2 / ((n + 3 : ℕ) : ℝ)) *
          (p * (1 - p ^ (4 * (n + 1))) / (1 - p ^ 4) - p ^ (n + 1) / (1 - p)))
        atTop (nhds (objFun p)) := by
      have hp_t : Tendsto (fun n : ℕ => p ^ (n + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).comp (tendsto_add_atTop_nat 1)
      have hp4_t : Tendsto (fun n : ℕ => p ^ (4 * (n + 1))) atTop (nhds 0) := by
        have hpow4 : (fun n : ℕ => p ^ (4 * (n + 1))) = (fun n : ℕ => (p ^ 4) ^ (n + 1)) := by
          ext n; rw [pow_mul]
        rw [hpow4]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp4_lt).comp
          (tendsto_add_atTop_nat 1)
      have hM_t : Tendsto (fun n : ℕ => (2 : ℝ) / ((n + 3 : ℕ) : ℝ)) atTop (nhds 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 3)
      have hlim_eq :
          (1 - p) * (p ^ 3 * (1 - 0) / (1 - p ^ 4) - 3 * 0 / (1 - p)) +
          3 * (1 - p) ^ 2 * (p ^ 2 * (1 - 0) / (1 - p ^ 4) - 2 * 0 / (1 - p)) +
          3 * (1 - p) ^ 3 * (2 / 3 - 0) * (p * (1 - 0) / (1 - p ^ 4) - 0 / (1 - p)) =
          objFun p := by
        have h1mp : 1 - p ≠ 0 := by linarith
        have h1mp4 : 1 - p ^ 4 ≠ 0 := by linarith
        have hden : 1 + p + p ^ 2 + p ^ 3 ≠ 0 := by positivity
        unfold objFun
        field_simp [h1mp, h1mp4, hden]
        ring
      rw [← hlim_eq]
      have ht1 : Tendsto (fun n : ℕ =>
          (1 - p) * (p ^ 3 * (1 - p ^ (4 * (n + 1))) / (1 - p ^ 4) - 3 * p ^ (n + 1) / (1 - p)))
          atTop (nhds ((1 - p) * (p ^ 3 * (1 - 0) / (1 - p ^ 4) - 3 * 0 / (1 - p)))) :=
        ((((tendsto_const_nhds.sub hp4_t).const_mul (p ^ 3)).div_const (1 - p ^ 4)).sub
          ((hp_t.const_mul 3).div_const (1 - p))).const_mul (1 - p)
      have ht2 : Tendsto (fun n : ℕ =>
          3 * (1 - p) ^ 2 *
            (p ^ 2 * (1 - p ^ (4 * (n + 1))) / (1 - p ^ 4) - 2 * p ^ (n + 1) / (1 - p)))
          atTop (nhds (3 * (1 - p) ^ 2 * (p ^ 2 * (1 - 0) / (1 - p ^ 4) - 2 * 0 / (1 - p)))) :=
        ((((tendsto_const_nhds.sub hp4_t).const_mul (p ^ 2)).div_const (1 - p ^ 4)).sub
          ((hp_t.const_mul 2).div_const (1 - p))).const_mul (3 * (1 - p) ^ 2)
      have ht3 : Tendsto (fun n : ℕ =>
          3 * (1 - p) ^ 3 * (2 / 3 - 2 / ((n + 3 : ℕ) : ℝ)) *
            (p * (1 - p ^ (4 * (n + 1))) / (1 - p ^ 4) - p ^ (n + 1) / (1 - p)))
          atTop (nhds (3 * (1 - p) ^ 3 * (2 / 3 - 0) *
            (p * (1 - 0) / (1 - p ^ 4) - 0 / (1 - p)))) :=
        ((tendsto_const_nhds.sub hM_t).const_mul (3 * (1 - p) ^ 3)).mul
          ((((tendsto_const_nhds.sub hp4_t).const_mul p).div_const (1 - p ^ 4)).sub
            (hp_t.div_const (1 - p)))
      exact (ht1.add ht2).add ht3
    have hENN := (ENNReal.continuous_ofReal.tendsto (objFun p)).comp hK_lim
    exact le_of_tendsto hENN (Eventually.of_forall fun n => happrox (n + 1) (n + 3) (by omega) (by omega))
  intro K M hK hM
  let ι := Fin K × Fin M
  let γ : ℝ := (1 / 4 : ℝ) ^ (M + 2)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ (1 / 4 : ℝ) ^ 3 := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  let val : ι → ℝ := fun kj => γ ^ (kj.1 : ℕ) * (1 - (1 / 4 : ℝ) ^ ((kj.2 : ℕ) + 1))
  have hval_ge : ∀ kj : ι, (3 / 4 : ℝ) * γ ^ (kj.1 : ℕ) ≤ val kj := by
    intro ⟨k, j⟩
    have hpow : (1 / 4 : ℝ) ^ ((j : ℕ) + 1) ≤ 1 / 4 := by
      have := pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        (Nat.succ_le_succ (Nat.zero_le (j : ℕ)))
      simpa using this
    have hgp : 0 ≤ γ ^ (k : ℕ) := by positivity
    unfold val; nlinarith
  have hval_le : ∀ kj : ι, val kj ≤ γ ^ (kj.1 : ℕ) := by
    intro ⟨k, j⟩
    have hgp : 0 ≤ γ ^ (k : ℕ) := by positivity
    have hq : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ ((j : ℕ) + 1) := by positivity
    unfold val; nlinarith
  have hval_nonneg : ∀ kj : ι, 0 ≤ val kj := fun kj =>
    le_trans (by positivity) (hval_ge kj)
  have h1mpK : 0 < 1 - p ^ K := by
    have : p ^ K < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
    linarith
  have h1mpK_le : 1 - p ^ K ≤ 1 := by
    have : 0 ≤ p ^ K := by positivity
    linarith
  let wtK : Fin K → ℝ := fun k => (1 - p) / (1 - p ^ K) * p ^ (k : ℕ)
  let wt : ι → ℝ := fun kj => wtK kj.1 / (M : ℝ)
  have hwt_nonneg : ∀ kj : ι, 0 ≤ wt kj := fun kj => by
    unfold wt wtK; positivity
  have hsum_wtK : ∑ k : Fin K, wtK k = 1 := by
    simp only [wtK, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => p ^ k) K]
    rw [geom_sum_eq hp1.ne]
    have h1mp : 1 - p ≠ 0 := by linarith
    have h1mpK' : 1 - p ^ K ≠ 0 := h1mpK.ne'
    have hp1' : p - 1 ≠ 0 := by linarith
    field_simp [h1mp, h1mpK', hp1']
    ring
  have hsum_wt : ∑ kj : ι, wt kj = 1 := by
    rw [Fintype.sum_prod_type]
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : ∀ k : Fin K, (M : ℝ) * (wtK k / (M : ℝ)) = wtK k := fun k =>
      mul_div_cancel₀ _ hM0
    simp_rw [hcancel]
    exact hsum_wtK
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let μ_disc : Measure ι := ∑ kj : ι, ENNReal.ofReal (wt kj) • Measure.dirac kj
  have hμd_sing : ∀ kj : ι, μ_disc {kj} = ENNReal.ofReal (wt kj) := by
    intro kj
    simp only [μ_disc, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton kj)]
    rw [Finset.sum_eq_single kj]
    · simp
    · intro b _ hne
      simp [Set.indicator_of_notMem (show b ∉ ({kj} : Set ι) by simpa using hne)]
    · intro h; exact absurd (Finset.mem_univ kj) h
  have hμd_prob : IsProbabilityMeasure μ_disc := by
    constructor
    simp only [μ_disc, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun kj _ => hwt_nonneg kj), hsum_wt, ENNReal.ofReal_one]
  have hval_meas : Measurable val := measurable_of_countable val
  let μ : Measure ℝ := Measure.map val μ_disc
  have hμ_prob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hval_meas.aemeasurable
  have hμ0 : μ (Iio 0) = 0 := by
    rw [Measure.map_apply hval_meas measurableSet_Iio]
    have hempty : val ⁻¹' Iio 0 = ∅ := by
      ext kj; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hval_nonneg kj
    rw [hempty, measure_empty]
  have hL_ge : OMA.S_arxiv_2412_15179.probIneq μ ≤ L :=
    le_iSup_of_le μ (le_iSup_of_le hμ_prob (le_iSup_of_le hμ0 le_rfl))
  let val4 : (Fin 4 → ι) → (Fin 4 → ℝ) := fun t i => val (t i)
  have hval4_meas : Measurable val4 := measurable_of_countable val4
  have hmap_pi : Measure.map val4 (Measure.pi fun _ : Fin 4 => μ_disc) =
      Measure.pi fun _ : Fin 4 => μ := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hval4_meas (MeasurableSet.univ_pi hs)]
    have hpre : val4 ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => val ⁻¹' s i) := by
      ext t; simp [val4]
    rw [hpre, Measure.pi_pi]
    congr 1; ext i
    rw [Measure.map_apply hval_meas (hs i)]
  have hwin_meas : MeasurableSet {x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3} :=
    measurableSet_lt (((measurable_pi_apply 0).add (measurable_pi_apply 1)).add
      (measurable_pi_apply 2)) (measurable_const.mul (measurable_pi_apply 3))
  have hprob_eq : OMA.S_arxiv_2412_15179.probIneq μ =
      (Measure.pi fun _ : Fin 4 => μ_disc)
        {t : Fin 4 → ι | val (t 0) + val (t 1) + val (t 2) < 2 * val (t 3)} := by
    unfold OMA.S_arxiv_2412_15179.probIneq
    rw [← hmap_pi, Measure.map_apply hval4_meas hwin_meas]
    rfl
  have hfinset_le : ∀ S : Finset (Fin 4 → ι),
      (∀ t ∈ S, val (t 0) + val (t 1) + val (t 2) < 2 * val (t 3)) →
      ENNReal.ofReal (∑ t ∈ S, ∏ i : Fin 4, wt (t i)) ≤ OMA.S_arxiv_2412_15179.probIneq μ := by
    intro S hS
    rw [hprob_eq]
    have hsub : (S : Set (Fin 4 → ι)) ⊆
        {t : Fin 4 → ι | val (t 0) + val (t 1) + val (t 2) < 2 * val (t 3)} :=
      fun t ht => hS t ht
    have hmeasS : (Measure.pi fun _ : Fin 4 => μ_disc) (S : Set (Fin 4 → ι)) =
        ENNReal.ofReal (∑ t ∈ S, ∏ i : Fin 4, wt (t i)) := by
      have hbi : (S : Set (Fin 4 → ι)) = ⋃ t ∈ S, ({t} : Set (Fin 4 → ι)) := by
        ext t; simp
      rw [hbi, measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => measurableSet_singleton _)]
      have hsing : ∀ t : Fin 4 → ι,
          (Measure.pi fun _ : Fin 4 => μ_disc) {t} = ENNReal.ofReal (∏ i : Fin 4, wt (t i)) := by
        intro t
        rw [Measure.pi_singleton]
        simp_rw [hμd_sing]
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hwt_nonneg (t i))]
      simp_rw [hsing]
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.prod_nonneg fun i _ => hwt_nonneg (t i))]
    rw [← hmeasS]
    exact measure_mono hsub
  let S1 : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 3).1 < (t 0).1 ∧ (t 3).1 < (t 1).1 ∧ (t 3).1 < (t 2).1
  let S2a : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 0).1 = (t 3).1 ∧ (t 3).1 < (t 1).1 ∧ (t 3).1 < (t 2).1
  let S2b : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 1).1 = (t 3).1 ∧ (t 3).1 < (t 0).1 ∧ (t 3).1 < (t 2).1
  let S2c : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 2).1 = (t 3).1 ∧ (t 3).1 < (t 0).1 ∧ (t 3).1 < (t 1).1
  let S3a : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 3).1 < (t 0).1 ∧ (t 1).1 = (t 3).1 ∧ (t 2).1 = (t 3).1 ∧
    ((t 1).2 < (t 3).2 ∨ (t 2).2 < (t 3).2)
  let S3b : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 3).1 < (t 1).1 ∧ (t 0).1 = (t 3).1 ∧ (t 2).1 = (t 3).1 ∧
    ((t 0).2 < (t 3).2 ∨ (t 2).2 < (t 3).2)
  let S3c : Finset (Fin 4 → ι) := Finset.univ.filter fun t =>
    (t 3).1 < (t 2).1 ∧ (t 0).1 = (t 3).1 ∧ (t 1).1 = (t 3).1 ∧
    ((t 0).2 < (t 3).2 ∨ (t 1).2 < (t 3).2)
  have hcase1 : ∀ t : Fin 4 → ι, (t 3).1 < (t 0).1 → (t 3).1 < (t 1).1 → (t 3).1 < (t 2).1 →
      val (t 0) + val (t 1) + val (t 2) < 2 * val (t 3) := by
    intro t h0 h1 h2
    have hpow : ∀ a : ι, (t 3).1 < a.1 → val a ≤ γ ^ ((t 3).1 : ℕ) * γ := by
      intro a ha
      have hle : ((t 3).1 : ℕ) + 1 ≤ (a.1 : ℕ) := ha
      calc val a ≤ γ ^ (a.1 : ℕ) := hval_le a
        _ ≤ γ ^ (((t 3).1 : ℕ) + 1) := pow_le_pow_of_le_one hγ_pos.le (by linarith) hle
        _ = γ ^ ((t 3).1 : ℕ) * γ := pow_succ _ _
    have hp0' := hpow (t 0) h0; have hp1' := hpow (t 1) h1; have hp2' := hpow (t 2) h2
    have h3 := hval_ge (t 3)
    have hgp : 0 < γ ^ ((t 3).1 : ℕ) := pow_pos hγ_pos _
    nlinarith
  have hcase2 : ∀ a b c d : ι, a.1 = d.1 → d.1 < b.1 → d.1 < c.1 →
      val a + val b + val c < 2 * val d := by
    intro a b c d ha hb hc
    have hpow : ∀ x : ι, d.1 < x.1 → val x ≤ γ ^ (d.1 : ℕ) * γ := by
      intro x hx
      calc val x ≤ γ ^ (x.1 : ℕ) := hval_le x
        _ ≤ γ ^ ((d.1 : ℕ) + 1) := pow_le_pow_of_le_one hγ_pos.le (by linarith) hx
        _ = γ ^ (d.1 : ℕ) * γ := pow_succ _ _
    have h1 := hval_le a; rw [ha] at h1
    have h2 := hpow b hb; have h3 := hpow c hc; have h4 := hval_ge d
    have hgp : 0 < γ ^ (d.1 : ℕ) := pow_pos hγ_pos _
    nlinarith
  have hcase3 : ∀ a b c d : ι, d.1 < a.1 → b.1 = d.1 → c.1 = d.1 → (b.2 < d.2 ∨ c.2 < d.2) →
      val a + val b + val c < 2 * val d := by
    intro a b c d ha hb hc hlt
    have hgp : 0 < γ ^ (d.1 : ℕ) := pow_pos hγ_pos _
    have ha' : val a ≤ γ ^ (d.1 : ℕ) * γ := by
      calc val a ≤ γ ^ (a.1 : ℕ) := hval_le a
        _ ≤ γ ^ ((d.1 : ℕ) + 1) := pow_le_pow_of_le_one hγ_pos.le (by linarith) ha
        _ = γ ^ (d.1 : ℕ) * γ := pow_succ _ _
    have hγ_lt : γ < (1 / 4 : ℝ) ^ ((d.2 : ℕ) + 1) := by
      apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
      have := d.2.isLt; omega
    have hstep : ∀ x y : ι, x.1 = d.1 → y.1 = d.1 → x.2 < d.2 →
        val x + val y ≤ γ ^ (d.1 : ℕ) * (2 - 4 * (1 / 4 : ℝ) ^ ((d.2 : ℕ) + 1)) := by
      intro x y hx hy hxd
      have h4pow : 4 * (1 / 4 : ℝ) ^ ((d.2 : ℕ) + 1) ≤ (1 / 4 : ℝ) ^ ((x.2 : ℕ) + 1) := by
        have hle : (x.2 : ℕ) + 1 ≤ (d.2 : ℕ) := hxd
        have h1 := pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hle
        rw [pow_succ]; linarith
      have hy_le : val y ≤ γ ^ (d.1 : ℕ) := by rw [← hy]; exact hval_le y
      have hx_eq : val x = γ ^ (d.1 : ℕ) * (1 - (1 / 4 : ℝ) ^ ((x.2 : ℕ) + 1)) := by
        unfold val; rw [hx]
      nlinarith
    have hbc : val b + val c ≤ γ ^ (d.1 : ℕ) * (2 - 4 * (1 / 4 : ℝ) ^ ((d.2 : ℕ) + 1)) := by
      rcases hlt with hbd | hcd
      · exact hstep b c hb hc hbd
      · rw [add_comm]; exact hstep c b hc hb hcd
    have hd_eq : val d = γ ^ (d.1 : ℕ) * (1 - (1 / 4 : ℝ) ^ ((d.2 : ℕ) + 1)) := rfl
    nlinarith
  let Sall := S1 ∪ S2a ∪ S2b ∪ S2c ∪ S3a ∪ S3b ∪ S3c
  have hSall_win : ∀ t ∈ Sall, val (t 0) + val (t 1) + val (t 2) < 2 * val (t 3) := by
    intro t ht
    simp only [Sall, Finset.mem_union, S1, S2a, S2b, S2c, S3a, S3b, S3c,
      Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with (((((⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) |
      ⟨h0, h1, h2, h3⟩) | ⟨h0, h1, h2, h3⟩) | ⟨h0, h1, h2, h3⟩
    · exact hcase1 t h0 h1 h2
    · exact hcase2 (t 0) (t 1) (t 2) (t 3) h0 h1 h2
    · have := hcase2 (t 1) (t 0) (t 2) (t 3) h0 h1 h2; linarith
    · have := hcase2 (t 2) (t 0) (t 1) (t 3) h0 h1 h2; linarith
    · exact hcase3 (t 0) (t 1) (t 2) (t 3) h0 h1 h2 h3
    · have := hcase3 (t 1) (t 0) (t 2) (t 3) h0 h1 h2 h3; linarith
    · have := hcase3 (t 2) (t 0) (t 1) (t 3) h0 h1 h2 h3; linarith
  have hd_S1_S2a : Disjoint S1 S2a := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [S1, S2a, Finset.mem_filter] at h1 h2; exact ne_of_gt h1.2.1 h2.2.1
  have hd_12a_2b : Disjoint (S1 ∪ S2a) S2b := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [Finset.mem_union, S1, S2a, S2b, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1
    · exact ne_of_gt h1.2.2.1 h2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.1
  have hd_12ab_2c : Disjoint (S1 ∪ S2a ∪ S2b) S2c := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [Finset.mem_union, S1, S2a, S2b, S2c, Finset.mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1
    · exact ne_of_gt h1.2.2.2 h2.2.1
    · exact ne_of_gt h1.2.2.2 h2.2.1
    · exact ne_of_gt h1.2.2.2 h2.2.1
  have hd_12_3a : Disjoint (S1 ∪ S2a ∪ S2b ∪ S2c) S3a := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [Finset.mem_union, S1, S2a, S2b, S2c, S3a, Finset.mem_filter] at h1 h2
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact ne_of_gt h1.2.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.2.2 h2.2.2.2.1
    · exact ne_of_gt h1.2.2.2 h2.2.2.1
  have hd_123a_3b : Disjoint (S1 ∪ S2a ∪ S2b ∪ S2c ∪ S3a) S3b := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [Finset.mem_union, S1, S2a, S2b, S2c, S3a, S3b, Finset.mem_filter] at h1 h2
    rcases h1 with (((h1 | h1) | h1) | h1) | h1
    · exact ne_of_gt h1.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.2.2 h2.2.2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.1 h2.2.2.1
  have hd_123ab_3c : Disjoint (S1 ∪ S2a ∪ S2b ∪ S2c ∪ S3a ∪ S3b) S3c := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [Finset.mem_union, S1, S2a, S2b, S2c, S3a, S3b, S3c, Finset.mem_filter] at h1 h2
    rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
    · exact ne_of_gt h1.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.1 h2.2.2.1
    · exact ne_of_gt h1.2.1 h2.2.2.2.1
  let Wf : (Fin 4 → ι) → ℝ := fun t => ∏ i : Fin 4, wt (t i)
  have hsum_all : ∑ t ∈ Sall, Wf t =
      (∑ t ∈ S1, Wf t) + (∑ t ∈ S2a, Wf t) + (∑ t ∈ S2b, Wf t) + (∑ t ∈ S2c, Wf t) +
      (∑ t ∈ S3a, Wf t) + (∑ t ∈ S3b, Wf t) + (∑ t ∈ S3c, Wf t) := by
    simp only [Sall]
    rw [Finset.sum_union hd_123ab_3c, Finset.sum_union hd_123a_3b, Finset.sum_union hd_12_3a,
        Finset.sum_union hd_12ab_2c, Finset.sum_union hd_12a_2b, Finset.sum_union hd_S1_S2a]
  have hperm_Wf : ∀ (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ι), Wf (t ∘ σ) = Wf t := fun σ t =>
    Equiv.prod_comp σ (fun i => wt (t i))
  have hS2b_eq : ∑ t ∈ S2b, Wf t = ∑ t ∈ S2a, Wf t := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    refine Finset.sum_bij (fun t _ => t ∘ σ) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S2b, S2a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢; exact ht
    · intro t1 _ t2 _ h; funext i; have := congrFun h (σ i); simpa [σ] using this
    · intro t ht; refine ⟨t ∘ σ, ?_, by funext i; simp [σ]⟩
      simp only [S2b, S2a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢; exact ht
    · intro t _; exact (hperm_Wf σ t).symm
  have hS2c_eq : ∑ t ∈ S2c, Wf t = ∑ t ∈ S2a, Wf t := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    refine Finset.sum_bij (fun t _ => t ∘ σ) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S2c, S2a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢; exact ⟨ht.1, ht.2.2, ht.2.1⟩
    · intro t1 _ t2 _ h; funext i; have := congrFun h (σ i); simpa [σ] using this
    · intro t ht; refine ⟨t ∘ σ, ?_, by funext i; simp [σ]⟩
      simp only [S2c, S2a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢; exact ⟨ht.1, ht.2.2, ht.2.1⟩
    · intro t _; exact (hperm_Wf σ t).symm
  have hS3b_eq : ∑ t ∈ S3b, Wf t = ∑ t ∈ S3a, Wf t := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    refine Finset.sum_bij (fun t _ => t ∘ σ) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S3b, S3a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢; exact ht
    · intro t1 _ t2 _ h; funext i; have := congrFun h (σ i); simpa [σ] using this
    · intro t ht; refine ⟨t ∘ σ, ?_, by funext i; simp [σ]⟩
      simp only [S3b, S3a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢; exact ht
    · intro t _; exact (hperm_Wf σ t).symm
  have hS3c_eq : ∑ t ∈ S3c, Wf t = ∑ t ∈ S3a, Wf t := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    refine Finset.sum_bij (fun t _ => t ∘ σ) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S3c, S3a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢
      exact ⟨ht.1, ht.2.2.1, ht.2.1, ht.2.2.2.symm⟩
    · intro t1 _ t2 _ h; funext i; have := congrFun h (σ i); simpa [σ] using this
    · intro t ht; refine ⟨t ∘ σ, ?_, by funext i; simp [σ]⟩
      simp only [S3c, S3a, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, σ] at ht ⊢
      exact ⟨ht.1, ht.2.2.1, ht.2.1, ht.2.2.2.symm⟩
    · intro t _; exact (hperm_Wf σ t).symm
  let tail : Fin K → ℝ := fun k => ∑ k' ∈ Finset.univ.filter (fun k' : Fin K => k < k'), wtK k'
  have hsum_j : ∀ k : Fin K, ∑ j : Fin M, wt (k, j) = wtK k := by
    intro k
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hM0
  have hsum_gt : ∀ k : Fin K,
      ∑ x ∈ Finset.univ.filter (fun x : ι => k < x.1), wt x = tail k := by
    intro k
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hstep : ∀ a : Fin K,
        (∑ b : Fin M, if k < a then wt (a, b) else 0) = if k < a then wtK a else 0 := by
      intro a
      by_cases hka : k < a
      · simp only [hka, ↓reduceIte]; exact hsum_j a
      · simp only [hka, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hstep]
    rw [← Finset.sum_filter]
  have hS1_eq : ∑ t ∈ S1, Wf t = ∑ k : Fin K, wtK k * (tail k) ^ 3 := by
    have h1 := sum_filter_four_prod (fun d a : ι => d.1 < a.1) (fun d b : ι => d.1 < b.1)
      (fun d c : ι => d.1 < c.1) wt
    change (∑ t ∈ S1, Wf t) = _ at h1
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hgt : (∑ x : ι, if k < x.1 then wt x else 0) = tail k := by
      rw [← Finset.sum_filter]; exact hsum_gt k
    simp only [hgt]
    calc ∑ j : Fin M, wt (k, j) * tail k * tail k * tail k
        = (∑ j : Fin M, wt (k, j)) * tail k * tail k * tail k := by
          simp_rw [← Finset.sum_mul]
      _ = wtK k * tail k ^ 3 := by rw [hsum_j]; ring
  have hS2a_eq : ∑ t ∈ S2a, Wf t = ∑ k : Fin K, wtK k ^ 2 * (tail k) ^ 2 := by
    have hsum_eq : ∀ k : Fin K, ∑ a : ι, (if a.1 = k then wt a else 0) = wtK k := by
      intro k
      rw [Fintype.sum_prod_type]
      have hstep : ∀ kb : Fin K, (∑ jb : Fin M, if kb = k then wt (kb, jb) else 0) =
          if kb = k then wtK kb else 0 := by
        intro kb; by_cases h : kb = k
        · simp only [h, ↓reduceIte]; exact hsum_j k
        · simp only [h, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hstep]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 := sum_filter_four_prod (fun d a : ι => a.1 = d.1) (fun d b : ι => d.1 < b.1)
      (fun d c : ι => d.1 < c.1) wt
    change (∑ t ∈ S2a, Wf t) = _ at h1
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hgt : (∑ x : ι, if k < x.1 then wt x else 0) = tail k := by
      rw [← Finset.sum_filter]; exact hsum_gt k
    simp only [hsum_eq, hgt]
    calc ∑ j : Fin M, wt (k, j) * wtK k * tail k * tail k
        = (∑ j : Fin M, wt (k, j)) * wtK k * tail k * tail k := by
          simp_rw [← Finset.sum_mul]
      _ = wtK k ^ 2 * tail k ^ 2 := by rw [hsum_j]; ring
  let Wcard : ℕ := (Finset.univ.filter fun t : Fin M × Fin M × Fin M =>
    t.1 < t.2.2 ∨ t.2.1 < t.2.2).card
  have hS3a_eq : ∑ t ∈ S3a, Wf t =
      ((Wcard : ℝ) / (M : ℝ) ^ 3) * ∑ k : Fin K, wtK k ^ 3 * tail k := by
    have h1 := sum_filter_four_split (fun d a : ι => d.1 < a.1)
      (fun d b c : ι => b.1 = d.1 ∧ c.1 = d.1 ∧ (b.2 < d.2 ∨ c.2 < d.2)) wt
    change (∑ t ∈ S3a, Wf t) = _ at h1
    rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hgt : (∑ a : ι, if k < a.1 then wt a else 0) = tail k := by
      rw [← Finset.sum_filter]; exact hsum_gt k
    have hinner : ∀ jd : Fin M,
        (∑ b : ι, ∑ c : ι,
          if b.1 = k ∧ c.1 = k ∧ (b.2 < jd ∨ c.2 < jd) then
            wt b * wt c * wt (k, jd) else 0) =
        ∑ jb : Fin M, ∑ jc : Fin M,
          if jb < jd ∨ jc < jd then (wtK k / (M : ℝ)) ^ 3 else 0 := by
      intro jd
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun jb _ => ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun jc _ => ?_
          simp only [wt, true_and]; split_ifs <;> ring
        · intro kc _ hne; apply Finset.sum_eq_zero; intro jc _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro kb _ hne; apply Finset.sum_eq_zero; intro jb _
        apply Finset.sum_eq_zero; intro c _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp only [hgt, hinner]
    have hW_sum : (∑ jd : Fin M, ∑ jb : Fin M, ∑ jc : Fin M,
        (if jb < jd ∨ jc < jd then (1 : ℝ) else 0)) = (Wcard : ℝ) := by
      simp only [Wcard, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jb _ => ?_
      rw [Finset.sum_comm]
    have hstep : (∑ jd : Fin M, tail k * ∑ jb : Fin M, ∑ jc : Fin M,
        if jb < jd ∨ jc < jd then (wtK k / (M : ℝ)) ^ 3 else 0) =
        tail k * (wtK k / (M : ℝ)) ^ 3 *
          (∑ jd : Fin M, ∑ jb : Fin M, ∑ jc : Fin M,
            if jb < jd ∨ jc < jd then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jd _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun jb _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun jc _ => ?_
      split_ifs <;> ring
    rw [hstep, hW_sum, div_pow]
    ring
  have hwtK_ge : ∀ k : Fin K, (1 - p) * p ^ (k : ℕ) ≤ wtK k := by
    intro k
    have h1 : 1 ≤ 1 / (1 - p ^ K) := one_le_one_div h1mpK h1mpK_le
    have hnn : 0 ≤ (1 - p) * p ^ (k : ℕ) :=
      mul_nonneg (sub_nonneg.mpr hp1.le) (pow_nonneg hp0.le _)
    unfold wtK
    have heq : (1 - p) / (1 - p ^ K) * p ^ (k : ℕ) = (1 / (1 - p ^ K)) * ((1 - p) * p ^ (k : ℕ)) := by
      ring
    rw [heq]; exact le_mul_of_one_le_left hnn h1
  have htail_eq : ∀ k : Fin K, tail k = (p ^ ((k : ℕ) + 1) - p ^ K) / (1 - p ^ K) := by
    intro k
    have hsplit : ∑ k' : Fin K, wtK k' =
        (∑ k' ∈ Finset.univ.filter (fun k' : Fin K => k' ≤ k), wtK k') + tail k := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
        (fun k' : Fin K => k' ≤ k) wtK).symm
      rw [this]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k'; simp [not_le]
    have hle_sum : ∑ k' ∈ Finset.univ.filter (fun k' : Fin K => k' ≤ k), wtK k' =
        (1 - p ^ ((k : ℕ) + 1)) / (1 - p ^ K) := by
      have hbij : ∑ k' ∈ Finset.univ.filter (fun k' : Fin K => k' ≤ k), wtK k' =
          ∑ i ∈ Finset.range ((k : ℕ) + 1), (1 - p) / (1 - p ^ K) * p ^ i := by
        refine Finset.sum_bij (fun k' _ => (k' : ℕ)) ?_ ?_ ?_ ?_
        · intro k' hk'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk')
        · intro a _ b _ h; exact Fin.ext h
        · intro i hi
          have hi' : i ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine ⟨⟨i, lt_of_le_of_lt hi' k.isLt⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
        · intro _ _; rfl
      rw [hbij, ← Finset.mul_sum, geom_sum_eq hp1.ne]
      have h1mp : 1 - p ≠ 0 := by linarith only [hp1]
      have hp1' : p - 1 ≠ 0 := by linarith only [hp1]
      field_simp [h1mp, h1mpK.ne', hp1']
      ring
    rw [hsum_wtK, hle_sum] at hsplit
    have hne := h1mpK.ne'
    field_simp [hne] at hsplit ⊢
    linarith only [hsplit]
  have htail_ge : ∀ k : Fin K, p ^ ((k : ℕ) + 1) - p ^ K ≤ tail k := by
    intro k
    rw [htail_eq k]
    have hnum_nn : 0 ≤ p ^ ((k : ℕ) + 1) - p ^ K := by
      have hle : (k : ℕ) + 1 ≤ K := k.isLt
      have hpow := pow_le_pow_of_le_one hp0.le hp1.le hle
      linarith only [hpow]
    have h1 : 1 ≤ 1 / (1 - p ^ K) := one_le_one_div h1mpK h1mpK_le
    have : (p ^ ((k : ℕ) + 1) - p ^ K) / (1 - p ^ K) =
        (1 / (1 - p ^ K)) * (p ^ ((k : ℕ) + 1) - p ^ K) := by ring
    rw [this]; exact le_mul_of_one_le_left hnum_nn h1
  have htail_nn : ∀ k : Fin K, 0 ≤ tail k := fun k =>
    Finset.sum_nonneg fun k' _ => by unfold wtK; positivity
  have hsum_p4 : ∑ k : Fin K, p ^ (4 * (k : ℕ)) = (1 - p ^ (4 * K)) / (1 - p ^ 4) := by
    have h1 : ∑ k : Fin K, p ^ (4 * (k : ℕ)) = ∑ i ∈ Finset.range K, (p ^ 4) ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [h1, geom_sum_eq hp4_lt.ne]
    have hne1 : p ^ 4 - 1 ≠ 0 := by linarith only [hp4_lt]
    have hne2 : 1 - p ^ 4 ≠ 0 := by linarith only [hp4_lt]
    rw [← pow_mul]; field_simp [hne1, hne2]; ring
  have hsum_p1_le : ∑ k : Fin K, p ^ (k : ℕ) ≤ 1 / (1 - p) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => p ^ i) K, geom_sum_eq hp1.ne]
    have h1mp : 0 < 1 - p := by linarith only [hp1]
    have heq : (p ^ K - 1) / (p - 1) = (1 - p ^ K) / (1 - p) := by
      have hp1' : p - 1 ≠ 0 := by linarith only [hp1]
      field_simp [h1mp.ne', hp1']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right h1mpK_le h1mp.le
  have hb1 : (1 - p) * (p ^ 3 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 3 * p ^ K / (1 - p)) ≤
      ∑ t ∈ S1, Wf t := by
    rw [hS1_eq]
    have hterm : ∀ k : Fin K,
        (1 - p) * (p ^ 3 * p ^ (4 * (k : ℕ)) - 3 * p ^ K * p ^ (k : ℕ)) ≤
          wtK k * (tail k) ^ 3 := by
      intro k
      have ha : 0 ≤ p ^ ((k : ℕ) + 1) - p ^ K := by
        have hle := pow_le_pow_of_le_one hp0.le hp1.le (show (k : ℕ) + 1 ≤ K from k.isLt)
        linarith only [hle]
      have hcube : p ^ (3 * ((k : ℕ) + 1)) - 3 * p ^ K ≤ (p ^ ((k : ℕ) + 1) - p ^ K) ^ 3 := by
        set u := p ^ ((k : ℕ) + 1)
        set v := p ^ K
        have hu1 : u ≤ 1 := pow_le_one₀ hp0.le hp1.le
        have hu0 : 0 ≤ u := by positivity
        have hv0 : 0 ≤ v := by positivity
        have hvu : v ≤ u := by linarith only [ha]
        have h3 : p ^ (3 * ((k : ℕ) + 1)) = u ^ 3 := by rw [mul_comm, pow_mul]
        rw [h3]
        have hu2 : u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hu1 hu0 hu1
        have h1 : (u - v) ^ 3 = u ^ 3 - 3 * u ^ 2 * v + 3 * u * v ^ 2 - v ^ 3 := by ring
        have h2 : 3 * u ^ 2 * v ≤ 3 * v := by
          have := mul_le_mul_of_nonneg_right hu2 hv0; linarith only [this]
        have h4 : v ^ 3 ≤ 3 * u * v ^ 2 := by
          have := mul_le_mul_of_nonneg_right hvu (sq_nonneg v)
          have hnn : 0 ≤ u * v ^ 2 := mul_nonneg hu0 (sq_nonneg v)
          have hv3 : v ^ 3 = v * v ^ 2 := by ring
          linarith only [this, hnn, hv3]
        linarith only [h1, h2, h4]
      have ht3 : (p ^ ((k : ℕ) + 1) - p ^ K) ^ 3 ≤ (tail k) ^ 3 :=
        pow_le_pow_left₀ ha (htail_ge k) 3
      have hwt_nn : 0 ≤ (1 - p) * p ^ (k : ℕ) :=
        mul_nonneg (sub_nonneg.mpr hp1.le) (pow_nonneg hp0.le _)
      have hpow_eq : p ^ (k : ℕ) * p ^ (3 * ((k : ℕ) + 1)) = p ^ 3 * p ^ (4 * (k : ℕ)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hstep : (1 - p) * p ^ (k : ℕ) * (p ^ (3 * ((k : ℕ) + 1)) - 3 * p ^ K) ≤
          wtK k * (tail k) ^ 3 := by
        calc (1 - p) * p ^ (k : ℕ) * (p ^ (3 * ((k : ℕ) + 1)) - 3 * p ^ K)
            ≤ (1 - p) * p ^ (k : ℕ) * (tail k) ^ 3 :=
              mul_le_mul_of_nonneg_left (le_trans hcube ht3) hwt_nn
          _ ≤ wtK k * (tail k) ^ 3 :=
              mul_le_mul_of_nonneg_right (hwtK_ge k) (pow_nonneg (htail_nn k) 3)
      have hrew : (1 - p) * (p ^ 3 * p ^ (4 * (k : ℕ)) - 3 * p ^ K * p ^ (k : ℕ)) =
          (1 - p) * p ^ (k : ℕ) * (p ^ (3 * ((k : ℕ) + 1)) - 3 * p ^ K) := by
        rw [← hpow_eq]; ring
      linarith only [hstep, hrew]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_p4] at hsum
    have h1mp : 0 ≤ 1 - p := by linarith only [hp1]
    have h3pK : 0 ≤ 3 * p ^ K := by positivity
    have hle1 : 3 * p ^ K * (∑ k : Fin K, p ^ (k : ℕ)) ≤ 3 * p ^ K / (1 - p) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsum_p1_le h3pK
    have hle2 : p ^ 3 * ((1 - p ^ (4 * K)) / (1 - p ^ 4)) = p ^ 3 * (1 - p ^ (4 * K)) / (1 - p ^ 4) := by
      ring
    have hdiff : p ^ 3 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 3 * p ^ K / (1 - p) ≤
        p ^ 3 * ((1 - p ^ (4 * K)) / (1 - p ^ 4)) - 3 * p ^ K * ∑ k : Fin K, p ^ (k : ℕ) := by
      linarith only [hle1, hle2]
    exact le_trans (mul_le_mul_of_nonneg_left hdiff h1mp) hsum
  have hb2 : (1 - p) ^ 2 * (p ^ 2 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 2 * p ^ K / (1 - p)) ≤
      ∑ t ∈ S2a, Wf t := by
    rw [hS2a_eq]
    have hterm : ∀ k : Fin K,
        (1 - p) ^ 2 * (p ^ 2 * p ^ (4 * (k : ℕ)) - 2 * p ^ K * p ^ (k : ℕ)) ≤
          wtK k ^ 2 * (tail k) ^ 2 := by
      intro k
      have ha : 0 ≤ p ^ ((k : ℕ) + 1) - p ^ K := by
        have hle := pow_le_pow_of_le_one hp0.le hp1.le (show (k : ℕ) + 1 ≤ K from k.isLt)
        linarith only [hle]
      have hsq : p ^ (2 * ((k : ℕ) + 1)) - 2 * p ^ K ≤ (p ^ ((k : ℕ) + 1) - p ^ K) ^ 2 := by
        set u := p ^ ((k : ℕ) + 1)
        set v := p ^ K
        have hu1 : u ≤ 1 := pow_le_one₀ hp0.le hp1.le
        have hv0 : 0 ≤ v := by positivity
        have hpow2 : p ^ (2 * ((k : ℕ) + 1)) = u ^ 2 := by rw [mul_comm, pow_mul]
        have hexp : (u - v) ^ 2 = u ^ 2 - 2 * u * v + v ^ 2 := by ring
        have huv : 2 * u * v ≤ 2 * v := by
          have := mul_le_mul_of_nonneg_right hu1 hv0; linarith only [this]
        have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
        rw [hpow2]; linarith only [hexp, huv, hv2]
      have ht2 : (p ^ ((k : ℕ) + 1) - p ^ K) ^ 2 ≤ (tail k) ^ 2 :=
        pow_le_pow_left₀ ha (htail_ge k) 2
      have hwt2 : ((1 - p) * p ^ (k : ℕ)) ^ 2 ≤ wtK k ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hp1.le) (pow_nonneg hp0.le _)) (hwtK_ge k) 2
      have hpow_eq : (p ^ (k : ℕ)) ^ 2 * p ^ (2 * ((k : ℕ) + 1)) = p ^ 2 * p ^ (4 * (k : ℕ)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have hp2_le : (p ^ (k : ℕ)) ^ 2 ≤ p ^ (k : ℕ) := by
        rw [sq]; exact mul_le_of_le_one_right (pow_nonneg hp0.le _) (pow_le_one₀ hp0.le hp1.le)
      have hstep : ((1 - p) * p ^ (k : ℕ)) ^ 2 * (p ^ (2 * ((k : ℕ) + 1)) - 2 * p ^ K) ≤
          wtK k ^ 2 * (tail k) ^ 2 := by
        calc ((1 - p) * p ^ (k : ℕ)) ^ 2 * (p ^ (2 * ((k : ℕ) + 1)) - 2 * p ^ K)
            ≤ ((1 - p) * p ^ (k : ℕ)) ^ 2 * (tail k) ^ 2 :=
              mul_le_mul_of_nonneg_left (le_trans hsq ht2) (sq_nonneg _)
          _ ≤ wtK k ^ 2 * (tail k) ^ 2 :=
              mul_le_mul_of_nonneg_right hwt2 (sq_nonneg _)
      have hrew : ((1 - p) * p ^ (k : ℕ)) ^ 2 * (p ^ (2 * ((k : ℕ) + 1)) - 2 * p ^ K) =
          (1 - p) ^ 2 * (p ^ 2 * p ^ (4 * (k : ℕ)) - 2 * p ^ K * (p ^ (k : ℕ)) ^ 2) := by
        rw [mul_pow, mul_sub, mul_assoc, hpow_eq]; ring
      have hcomp : (1 - p) ^ 2 * (p ^ 2 * p ^ (4 * (k : ℕ)) - 2 * p ^ K * p ^ (k : ℕ)) ≤
          (1 - p) ^ 2 * (p ^ 2 * p ^ (4 * (k : ℕ)) - 2 * p ^ K * (p ^ (k : ℕ)) ^ 2) := by
        have h2pK : 0 ≤ 2 * p ^ K := by positivity
        have hsub : 2 * p ^ K * (p ^ (k : ℕ)) ^ 2 ≤ 2 * p ^ K * p ^ (k : ℕ) :=
          mul_le_mul_of_nonneg_left hp2_le h2pK
        exact mul_le_mul_of_nonneg_left (by linarith only [hsub]) (sq_nonneg _)
      linarith only [hstep, hrew, hcomp]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_p4] at hsum
    have hnn : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
    have h2pK : 0 ≤ 2 * p ^ K := by positivity
    have hle1 : 2 * p ^ K * (∑ k : Fin K, p ^ (k : ℕ)) ≤ 2 * p ^ K / (1 - p) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsum_p1_le h2pK
    have hle2 : p ^ 2 * ((1 - p ^ (4 * K)) / (1 - p ^ 4)) = p ^ 2 * (1 - p ^ (4 * K)) / (1 - p ^ 4) := by
      ring
    have hdiff : p ^ 2 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 2 * p ^ K / (1 - p) ≤
        p ^ 2 * ((1 - p ^ (4 * K)) / (1 - p ^ 4)) - 2 * p ^ K * ∑ k : Fin K, p ^ (k : ℕ) := by
      linarith only [hle1, hle2]
    exact le_trans (mul_le_mul_of_nonneg_left hdiff hnn) hsum
  have hb3 : (1 - p) ^ 3 * (2 / 3 - 2 / (M : ℝ)) *
      (p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p)) ≤
      ∑ t ∈ S3a, Wf t := by
    rw [hS3a_eq]
    have hW_ratio : (2 / 3 : ℝ) - 2 / (M : ℝ) ≤ (Wcard : ℝ) / (M : ℝ) ^ 3 := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have hcardR : (2 : ℝ) * (M : ℝ) ^ 3 ≤ 3 * (Wcard : ℝ) + 6 * (M : ℝ) ^ 2 := by
        exact_mod_cast card_triples_gt_min M
      have hM3 : (0 : ℝ) < (M : ℝ) ^ 3 := pow_pos hMpos 3
      rw [le_div_iff₀ hM3]
      have hrew : (2 / 3 - 2 / (M : ℝ)) * (M : ℝ) ^ 3 = (2 * (M : ℝ) ^ 3 - 6 * (M : ℝ) ^ 2) / 3 := by
        field_simp [hMpos.ne']; ring
      rw [hrew]; linarith only [hcardR]
    have hsum3_nn : 0 ≤ ∑ k : Fin K, wtK k ^ 3 * tail k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (by unfold wtK; positivity) 3) (htail_nn k)
    have hsum3_ge : (1 - p) ^ 3 * (p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p)) ≤
        ∑ k : Fin K, wtK k ^ 3 * tail k := by
      have hterm : ∀ k : Fin K,
          (1 - p) ^ 3 * (p * p ^ (4 * (k : ℕ)) - p ^ K * p ^ (k : ℕ)) ≤
            wtK k ^ 3 * tail k := by
        intro k
        have hwt3 : ((1 - p) * p ^ (k : ℕ)) ^ 3 ≤ wtK k ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hp1.le) (pow_nonneg hp0.le _)) (hwtK_ge k) 3
        have hpow_eq : (p ^ (k : ℕ)) ^ 3 * p ^ ((k : ℕ) + 1) = p * p ^ (4 * (k : ℕ)) := by
          rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; omega
        have hp3_le : (p ^ (k : ℕ)) ^ 3 ≤ p ^ (k : ℕ) := by
          have h1 : p ^ (k : ℕ) ≤ 1 := pow_le_one₀ hp0.le hp1.le
          have h2 : (p ^ (k : ℕ)) ^ 2 ≤ 1 := by
            rw [sq]; exact mul_le_one₀ h1 (pow_nonneg hp0.le _) h1
          have h3 : (p ^ (k : ℕ)) ^ 3 = (p ^ (k : ℕ)) ^ 2 * p ^ (k : ℕ) := by ring
          rw [h3]; exact mul_le_of_le_one_left (pow_nonneg hp0.le _) h2
        have hstep : ((1 - p) * p ^ (k : ℕ)) ^ 3 * (p ^ ((k : ℕ) + 1) - p ^ K) ≤
            wtK k ^ 3 * tail k := by
          calc ((1 - p) * p ^ (k : ℕ)) ^ 3 * (p ^ ((k : ℕ) + 1) - p ^ K)
              ≤ ((1 - p) * p ^ (k : ℕ)) ^ 3 * tail k :=
                mul_le_mul_of_nonneg_left (htail_ge k)
                  (pow_nonneg (mul_nonneg (sub_nonneg.mpr hp1.le) (pow_nonneg hp0.le _)) 3)
            _ ≤ wtK k ^ 3 * tail k := mul_le_mul_of_nonneg_right hwt3 (htail_nn k)
        have hrew : ((1 - p) * p ^ (k : ℕ)) ^ 3 * (p ^ ((k : ℕ) + 1) - p ^ K) =
            (1 - p) ^ 3 * (p * p ^ (4 * (k : ℕ)) - p ^ K * (p ^ (k : ℕ)) ^ 3) := by
          rw [mul_pow, mul_sub, mul_assoc, hpow_eq]; ring
        have hnn : 0 ≤ (1 - p) ^ 3 := pow_nonneg (by linarith only [hp1]) 3
        have hpK : 0 ≤ p ^ K := by positivity
        have hsub : p ^ K * (p ^ (k : ℕ)) ^ 3 ≤ p ^ K * p ^ (k : ℕ) :=
          mul_le_mul_of_nonneg_left hp3_le hpK
        have hcomp : (1 - p) ^ 3 * (p * p ^ (4 * (k : ℕ)) - p ^ K * p ^ (k : ℕ)) ≤
            (1 - p) ^ 3 * (p * p ^ (4 * (k : ℕ)) - p ^ K * (p ^ (k : ℕ)) ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsub]) hnn
        linarith only [hstep, hrew, hcomp]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_p4] at hsum
      have hnn : 0 ≤ (1 - p) ^ 3 := pow_nonneg (by linarith only [hp1]) 3
      have hpK : 0 ≤ p ^ K := by positivity
      have hle1 : p ^ K * (∑ k : Fin K, p ^ (k : ℕ)) ≤ p ^ K / (1 - p) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsum_p1_le hpK
      have hle2 : p * ((1 - p ^ (4 * K)) / (1 - p ^ 4)) = p * (1 - p ^ (4 * K)) / (1 - p ^ 4) := by
        ring
      have hdiff : p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p) ≤
          p * ((1 - p ^ (4 * K)) / (1 - p ^ 4)) - p ^ K * ∑ k : Fin K, p ^ (k : ℕ) := by
        linarith only [hle1, hle2]
      exact le_trans (mul_le_mul_of_nonneg_left hdiff hnn) hsum
    have hM_pos : 0 ≤ (2 / 3 : ℝ) - 2 / (M : ℝ) := by
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hdiv : (2 : ℝ) / (M : ℝ) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM3
      linarith only [hdiv]
    calc (1 - p) ^ 3 * (2 / 3 - 2 / (M : ℝ)) *
          (p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p))
        = (2 / 3 - 2 / (M : ℝ)) *
          ((1 - p) ^ 3 * (p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p))) := by ring
      _ ≤ (2 / 3 - 2 / (M : ℝ)) * (∑ k : Fin K, wtK k ^ 3 * tail k) :=
          mul_le_mul_of_nonneg_left hsum3_ge hM_pos
      _ ≤ ((Wcard : ℝ) / (M : ℝ) ^ 3) * (∑ k : Fin K, wtK k ^ 3 * tail k) :=
          mul_le_mul_of_nonneg_right hW_ratio hsum3_nn
  have htotal :
      (1 - p) * (p ^ 3 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 3 * p ^ K / (1 - p)) +
      3 * (1 - p) ^ 2 * (p ^ 2 * (1 - p ^ (4 * K)) / (1 - p ^ 4) - 2 * p ^ K / (1 - p)) +
      3 * (1 - p) ^ 3 * (2 / 3 - 2 / (M : ℝ)) *
        (p * (1 - p ^ (4 * K)) / (1 - p ^ 4) - p ^ K / (1 - p)) ≤
      ∑ t ∈ Sall, Wf t := by
    rw [hsum_all, hS2b_eq, hS2c_eq, hS3b_eq, hS3c_eq]
    linarith only [hb1, hb2, hb3]
  exact le_trans (ENNReal.ofReal_le_ofReal htotal) (le_trans (hfinset_le Sall hSall_win) hL_ge)

end Arxiv241215179Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_15179.main := by
  obtain ⟨p, hpL, hpU, hp0⟩ := Arxiv241215179Proof.exists_pStar
  apply le_antisymm
  · refine iSup_le fun μ => iSup_le fun hP => iSup_le fun h0 => ?_
    have h1 := Arxiv241215179Proof.upper_bound_general p hpL hpU hp0 μ h0
    have hmem : Arxiv241215179Proof.objFun p ∈
        (fun q : ℝ => q * (2 - q) / (1 + q + q ^ 2 + q ^ 3)) '' Set.Ioo 0 1 :=
      ⟨p, ⟨by linarith, by linarith⟩, rfl⟩
    have hbdd : BddAbove ((fun q : ℝ => q * (2 - q) / (1 + q + q ^ 2 + q ^ 3)) '' Set.Ioo 0 1) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
      have hden : 1 ≤ 1 + q + q ^ 2 + q ^ 3 := by nlinarith [sq_nonneg q]
      have hnum : q * (2 - q) ≤ 2 := by nlinarith [sq_nonneg (q - 1)]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    exact le_trans h1 (ENNReal.ofReal_le_ofReal (le_csSup hbdd hmem))
  · refine ENNReal.ofReal_le_iff_le_toReal ?_ |>.mpr ?_
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine iSup_le fun μ => iSup_le fun hP => iSup_le fun _ => ?_
      have : MeasureTheory.IsProbabilityMeasure μ := hP
      exact MeasureTheory.prob_le_one
    · refine csSup_le ?_ ?_
      · exact ⟨_, ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      · rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
        have hle := Arxiv241215179Proof.lower_bound_for_p q hq0 hq1
        have htop : (⨆ (μ : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsProbabilityMeasure μ)
            (_ : μ (Set.Iio 0) = 0), OMA.S_arxiv_2412_15179.probIneq μ) ≠ ⊤ := by
          refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
          refine iSup_le fun μ => iSup_le fun hP => iSup_le fun _ => ?_
          have : MeasureTheory.IsProbabilityMeasure μ := hP
          exact MeasureTheory.prob_le_one
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
